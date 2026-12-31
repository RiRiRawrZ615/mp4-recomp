/* SwitchRecomp - Copyright 2026 MZ Labs
   Licensed under the Apache License 2.0. See LICENSE.txt and NOTICE.txt;
   any copy or derived work must keep the credit to SwitchRecomp by MZ Labs. */
/* GL 4.3 renderer for the Maxwell command stream. Runs on its own thread like the real GPU: the game
   submits pushbuffers, we execute them and signal syncpoints. Textures, buffers and shaders are
   translated once and cached. */
#include "gpu.h"
#include <time.h>
#include <math.h>
#include <ctype.h>
#include "glfn.h"
#include "shader.h"
#ifdef _WIN32
#include <windows.h>
#include <stdbool.h>
#include "renderdoc_app.h"
#endif

int g_gl=0;                     /* active renderer */
int gl_frontend_available;
static int g_gl_ready;
#include "glq.h"

/* the program this file last bound: code that borrows the program slot (astc_gl.inc's decoder) puts it back from here.
   Asking GL instead (GL_CURRENT_PROGRAM) waits for the GL thread to finish everything queued */
static GLuint g_prog_shadow;
static void gl_use_program_shadowed(GLuint p){ g_prog_shadow=p; p_glUseProgram(p); }
#undef glUseProgram
#define glUseProgram gl_use_program_shadowed

/* GL calls in this file go through glq when it's on */
#define backend_gl_proc glq_proc
#define backend_gl_swap glq_swap
#define backend_gl_worker_current glq_worker_current

/* Object-name queries synchronously drain glq. Reserve names in batches so
   first-use texture/buffer setup can remain queued behind preceding work. */
typedef void (APIENTRY*NameGenerator)(GLsizei,GLuint*);
typedef struct {GLuint ids[1024];u32 left;} NamePool;
static NamePool tex_names,buffer_names,fbo_names,vao_names,sampler_names;
static u64 name_allocations,name_batches,name_wait_ns;
static void name_pool_get(NamePool*pool,NameGenerator gen,GLsizei n,GLuint*out){
  if(n<=0){gen(n,out);return;}
  static int nopool=-1; if(nopool<0) nopool=getenv("SWR_NO_NAME_POOL")!=NULL;
  if(nopool){u64 start=plat_ns();gen(n,out);name_wait_ns+=plat_ns()-start;name_batches++;name_allocations+=(u32)n;return;}
  for(GLsizei i=0;i<n;i++){if(!pool->left){u64 start=plat_ns();gen(1024,pool->ids);name_wait_ns+=plat_ns()-start;name_batches++;pool->left=1024;}out[i]=pool->ids[--pool->left];name_allocations++;}
}
static void pooled_textures(GLsizei n,GLuint*out){name_pool_get(&tex_names,p_glGenTextures,n,out);}
static void pooled_buffers(GLsizei n,GLuint*out){name_pool_get(&buffer_names,p_glGenBuffers,n,out);}
static void pooled_fbos(GLsizei n,GLuint*out){name_pool_get(&fbo_names,p_glGenFramebuffers,n,out);}
static void pooled_vaos(GLsizei n,GLuint*out){name_pool_get(&vao_names,p_glGenVertexArrays,n,out);}
static u64 sampler_query_ns,sampler_query_calls;
static void pooled_samplers(GLsizei n,GLuint*out){u64 start=plat_ns();if(getenv("SWR_NO_SAMPLER_POOL"))p_glGenSamplers(n,out);else name_pool_get(&sampler_names,p_glGenSamplers,n,out);sampler_query_ns+=plat_ns()-start;sampler_query_calls++;}
#undef glGenTextures
#undef glGenBuffers
#undef glGenFramebuffers
#undef glGenVertexArrays
#undef glGenSamplers
#define glGenTextures pooled_textures
#define glGenBuffers pooled_buffers
#define glGenFramebuffers pooled_fbos
#define glGenVertexArrays pooled_vaos
#define glGenSamplers pooled_samplers

extern int backend_gl_create(void); extern void* backend_gl_proc(const char*); extern void backend_gl_swap(void); extern void backend_window_size(int*,int*);
u64 g_draws;
static __thread int t_gpu_thread;   /* GL context owner */
static void cs_complete(int wait); static void cs_kick_async(void); static int cs_inflight(void); static void cs_submit_done(u32 id, u32 n);
int g_diag_draws; static u64 g_gpu_busy; static u64 st_tex_ok, st_tex_null, st_tex_mismatch, st_tex_rt;

u64 gpu_busy_ns(void){ return __atomic_load_n(&g_gpu_busy,__ATOMIC_RELAXED); }
extern u32 g_submit_epoch;
static u64 st_compiling, st_cb_skip, st_cb_bytes, st_vb_hashed, st_vb_up, st_tex_up; static u64 st_noshader, st_shfail, st_noprog, st_nort, st_drawn, st_clears, st_pres_rt, st_pres_cpu, st_shaders;
extern int g_opt_res;
static float g_scale=1.0f;       /* internal res scale, 0.25..4 */
static u32 SC(u32 v){ u32 r=(u32)(v*g_scale+0.5f); return r? r : 1; }
static u32 g_last_cw, g_last_ch;   /* last color target size, used to spot shadow passes */
static float fabsf_(float x){ return x<0? -x : x; }
u32 fmt_bpp_2d(u32 f);

/* ============================================================ work queue */
enum { WK_SUBMIT, WK_PRESENT_CPU, WK_PRESENT_ADDR, WK_SHOT, WK_SYNC, WK_DUMP };
typedef struct { int kind; u64* ent; u32 n, syncpt, incs; u32* px; int w,h; u64 addr; u32 fmt; PCond* done_cv; volatile int* done; char path[256]; u64 result; u64 sub_ns,queued_ns; } Work;
#define QN 1024
static int trace_work_enabled;
static Work q[QN]; static int qh, qt; static PMutex g_ql; static PCond g_qcv, g_qspace;
static PCond g_frame_consumed_cv;

static void q_push(Work* w){
  if(trace_work_enabled)w->queued_ns=plat_ns();
  pm_lock(&g_ql); while(((qh+1)%QN)==qt) pc_wait(&g_qspace,&g_ql,1000000); q[qh]=*w; qh=(qh+1)%QN; pc_signal(&g_qcv); pm_unlock(&g_ql); }

static int q_pop(Work* w, i64 timeout){
  pm_lock(&g_ql); if(qh==qt) pc_wait(&g_qcv,&g_ql,timeout); if(qh==qt){ pm_unlock(&g_ql); return 0; }
  *w=q[qt]; qt=(qt+1)%QN; pc_signal(&g_qspace); pm_unlock(&g_ql); return 1; }

/* ============================================================ GL helpers */
/* Every source goes to the driver with a comment unique to this compile. Mesa skips the GLSL compile of a source it has seen
   before and expects the link to come from its disk cache; when that lookup misses, Mesa 26.2.6 links a shader with no IR and
   crashes in link_intrastage_shaders (a read at address 8 on a compile thread, rarely, seconds into a new area). A source never
   seen before always compiles, and the compiled-code cache under it is keyed by the shader, not this text, so it still hits.
   Only what reaches the driver changes: Sh.src and the cache keys made from it don't */
static void sh_source(GLuint sh, const char* src){
  static u64 base; static volatile u64 count; if(!base) base=plat_ns();
  char nonce[40]; snprintf(nonce,sizeof nonce,"\n// swr %016llx\n",(unsigned long long)(base^__atomic_add_fetch(&count,1,__ATOMIC_RELAXED)));
  const char* parts[2]={src,nonce}; glShaderSource(sh,2,parts,NULL); }
static GLuint compile(GLenum type, const char* src, char* err, int errn){
  GLuint s=glCreateShader(type); sh_source(s,src); glCompileShader(s); GLint ok=0; glGetShaderiv(s,GL_COMPILE_STATUS,&ok);
  if(!ok){ if(err) glGetShaderInfoLog(s,errn,NULL,err); glDeleteShader(s); return 0; } return s; }

static GLuint link2(GLuint a, GLuint b, GLuint c3){
  GLuint p=glCreateProgram(); if(a) glAttachShader(p,a); if(b) glAttachShader(p,b); if(c3) glAttachShader(p,c3); glLinkProgram(p);
  GLint ok=0; glGetProgramiv(p,GL_LINK_STATUS,&ok); if(!ok){ char log[2048]; glGetProgramInfoLog(p,2048,NULL,log); WARN("GL link: %s\n",log); return 0; } return p; }

/* DLAA (dlss=1): vertex shaders expose gl_Position to transform feedback (buffer 0, 16 bytes a vertex), so the scene's
   depth-prepass draws can be captured and replayed for motion vectors. Only with DLAA on: the default build's shader
   text, and so its cached binaries, stay as they were (the binary cache is keyed by the text) */
extern int snxvk_dlss_mode;
static char* dlg_vs_xfb(char* src){
  static const char* decl="out gl_PerVertex { invariant vec4 gl_Position;";
  if(snxvk_dlss_mode<=0 || !src) return src;
  char* d=strstr(src,decl); char* nl=strchr(src,'\n'); if(!d || !nl || nl>d) return src;
  static const char* ext="#extension GL_ARB_enhanced_layouts : require\n";
  static const char* nd="out gl_PerVertex { layout(xfb_buffer=0, xfb_offset=0) invariant vec4 gl_Position;";
  size_t n=strlen(src)+strlen(ext)+strlen(nd)+1; char* o=malloc(n); if(!o) return src;
  size_t a=(size_t)(nl+1-src), b=(size_t)(d-src);
  memcpy(o,src,a); strcpy(o+a,ext); memcpy(o+a+strlen(ext),src+a,b-a); strcpy(o+a+strlen(ext)+(b-a),nd); strcat(o,d+strlen(decl));
  free(src); return o; }

/* ============================================================ formats */
typedef struct { GLenum ifmt, fmt, type; u8 bpp, bw, bh, compressed, depth, is_int, astc, dec; } GlFmt;
static const u8 ASTC_BWH[14][2]={{4,4},{5,4},{5,5},{6,5},{6,6},{8,5},{8,6},{8,8},{10,5},{10,6},{10,8},{10,10},{12,10},{12,12}};
/* GLES: anything the hw can't sample gets decoded on the CPU */
int g_gles; static int g_has_astc, g_has_s3tc, g_has_rgtc, g_has_bptc, g_has_dp;
extern int swr_bc_decode(int kind, const u8* src, u32 w, u32 h, u32* out);

static GlFmt F(GLenum i, GLenum f, GLenum t, int bpp){ GlFmt r={i,f,t,(u8)bpp,1,1,0,0,0,0,0}; r.is_int=(f==GL_RGBA_INTEGER||f==GL_RG_INTEGER||f==GL_RED_INTEGER); return r; }

static GlFmt FC(GLenum i, int bpp){ GlFmt r={i,0,0,(u8)bpp,4,4,1,0,0,0,0}; return r; }
static GlFmt FC8(GLenum i, int bpp){ static int geo8=-1; if(geo8<0) geo8=getenv("SWR_BPTC_GEO8")!=NULL;   /* build 17 REVERTS build 12: BC6H/BC7 (BPTC) blocks are 4x4 pixels at 16 bytes, the geometry FC always had. Build 12's 'BPTC blocks are 8x4' was false and this one line started the entire veil hunt: every level of the family was sized and copied at HALF its real bytes, so the driver rejected every level above 4x4 with 0x501 - and the only levels it 'accepted' were the cube's 4x4/2x2/1x1 tails, where both computations agree on exactly one 16B block, the precise accept/reject pattern the diag logged (L0-L4 rejected, L5-L7 accepted, on every face, in three separate sessions). The CPU decode was fed the same half-sized level (top of the image sane, the rest heap noise past the copy - see the archived bptcdiag_*_bptc.ppm), and 'the driver rejects BPTC uploads' was an artifact of this geometry, never the driver: builds 7-11 had FC's 4x4 and no 0x501 ever. SWR_BPTC_GEO8=1 restores the wrong math for experiments */
  if(geo8){ GlFmt r={i,0,0,(u8)bpp,8,4,1,0,0,0,0}; return r; } return FC(i,bpp); }

static GlFmt FASTC(int bw, int bh){ GlFmt r={GL_RGBA8,GL_RGBA,GL_UNSIGNED_BYTE,16,(u8)bw,(u8)bh,1,0,0,1,0}; return r; }

static GlFmt FD(GLenum i, GLenum f, GLenum t, int bpp){ GlFmt r={i,f,t,(u8)bpp,1,1,0,1,0,0,0}; return r; }

/* TIC: format, type of the first component, sRGB */
static GlFmt tic_format(u32 w0, int srgb){
  u32 f=w0&0x7F, ct=(w0>>7)&7;
  int flt= ct==7, sn= ct==1, ui= ct==4, si= ct==3;
  GlFmt r;
  switch(f){
    case 0x01: r= flt? F(GL_RGBA32F,GL_RGBA,GL_FLOAT,16) : ui? F(GL_RGBA32UI,GL_RGBA_INTEGER,GL_UNSIGNED_INT,16) : F(GL_RGBA32I,GL_RGBA_INTEGER,GL_INT,16); break;
    case 0x02: r= F(GL_RGB32F,GL_RGB,GL_FLOAT,12); break;
    case 0x03: r= flt? F(GL_RGBA16F,GL_RGBA,GL_HALF_FLOAT,8) : sn? F(GL_RGBA16_SNORM,GL_RGBA,GL_SHORT,8) : ui? F(GL_RGBA16UI,GL_RGBA_INTEGER,GL_UNSIGNED_SHORT,8) : si? F(GL_RGBA16I,GL_RGBA_INTEGER,GL_SHORT,8) : F(GL_RGBA16,GL_RGBA,GL_UNSIGNED_SHORT,8); break;
    case 0x04: r= flt? F(GL_RG32F,GL_RG,GL_FLOAT,8) : ui? F(GL_RG32UI,GL_RG_INTEGER,GL_UNSIGNED_INT,8) : F(GL_RG32I,GL_RG_INTEGER,GL_INT,8); break;
    case 0x07: case 0x08: r= sn? F(GL_RGBA8_SNORM,GL_RGBA,GL_BYTE,4) : ui? F(GL_RGBA8UI,GL_RGBA_INTEGER,GL_UNSIGNED_BYTE,4) : si? F(GL_RGBA8I,GL_RGBA_INTEGER,GL_BYTE,4) : F(srgb? GL_SRGB8_ALPHA8 : GL_RGBA8,GL_RGBA,GL_UNSIGNED_BYTE,4); break;
    case 0x09: r= ui? F(GL_RGB10_A2UI,GL_RGBA_INTEGER,GL_UNSIGNED_INT_2_10_10_10_REV,4) : F(GL_RGB10_A2,GL_RGBA,GL_UNSIGNED_INT_2_10_10_10_REV,4); break;
    case 0x0C: r= flt? F(GL_RG16F,GL_RG,GL_HALF_FLOAT,4) : sn? F(GL_RG16_SNORM,GL_RG,GL_SHORT,4) : ui? F(GL_RG16UI,GL_RG_INTEGER,GL_UNSIGNED_SHORT,4) : si? F(GL_RG16I,GL_RG_INTEGER,GL_SHORT,4) : F(GL_RG16,GL_RG,GL_UNSIGNED_SHORT,4); break;
    case 0x0F: r= flt? F(GL_R32F,GL_RED,GL_FLOAT,4) : ui? F(GL_R32UI,GL_RED_INTEGER,GL_UNSIGNED_INT,4) : F(GL_R32I,GL_RED_INTEGER,GL_INT,4); break;
    case 0x12: r= F(GL_RGBA4,GL_RGBA,GL_UNSIGNED_SHORT_4_4_4_4_REV,2); break;
    case 0x13: case 0x14: r= F(GL_RGB5_A1,GL_RGBA,GL_UNSIGNED_SHORT_1_5_5_5_REV,2); break;
    case 0x15: r= F(GL_RGB565,GL_RGB,GL_UNSIGNED_SHORT_5_6_5_REV,2); break;
    case 0x16: r= F(GL_RGB565,GL_RGB,GL_UNSIGNED_SHORT_5_6_5,2); break;
    case 0x18: r= sn? F(GL_RG8_SNORM,GL_RG,GL_BYTE,2) : ui? F(GL_RG8UI,GL_RG_INTEGER,GL_UNSIGNED_BYTE,2) : si? F(GL_RG8I,GL_RG_INTEGER,GL_BYTE,2) : F(GL_RG8,GL_RG,GL_UNSIGNED_BYTE,2); break;
    case 0x1B: r= flt? F(GL_R16F,GL_RED,GL_HALF_FLOAT,2) : sn? F(GL_R16_SNORM,GL_RED,GL_SHORT,2) : ui? F(GL_R16UI,GL_RED_INTEGER,GL_UNSIGNED_SHORT,2) : si? F(GL_R16I,GL_RED_INTEGER,GL_SHORT,2) : F(GL_R16,GL_RED,GL_UNSIGNED_SHORT,2); break;
    case 0x1D: case 0x1C: r= sn? F(GL_R8_SNORM,GL_RED,GL_BYTE,1) : ui? F(GL_R8UI,GL_RED_INTEGER,GL_UNSIGNED_BYTE,1) : si? F(GL_R8I,GL_RED_INTEGER,GL_BYTE,1) : F(GL_R8,GL_RED,GL_UNSIGNED_BYTE,1); break;
    case 0x20: r= F(GL_RGB9_E5,GL_RGB,GL_UNSIGNED_INT_5_9_9_9_REV,4); break;
    case 0x21: r= F(GL_R11F_G11F_B10F,GL_RGB,GL_UNSIGNED_INT_10F_11F_11F_REV,4); break;
    case 0x24: r= FC(srgb? 0x8C4D : 0x83F1,8); break;
    case 0x25: r= FC(srgb? 0x8C4E : 0x83F2,16); break;
    case 0x26: r= FC(srgb? 0x8C4F : 0x83F3,16); break;
    case 0x27: r= FC(sn? 0x8DBC : 0x8DBB,8); break;
    case 0x28: r= FC(sn? 0x8DBE : 0x8DBD,16); break;
    case 0x17: r= FC8(srgb? 0x8E8D : 0x8E8C,16); break;   /* build 12: 8x4 blocks */
    case 0x10: r= FC8(0x8E8E,16); break;   /* build 12: 8x4 blocks */
    case 0x11: r= FC8(0x8E8F,16); break;   /* build 12: 8x4 blocks; the atmosphere cube's format */
    case 0x40: r=FASTC(4,4); break; case 0x50: r=FASTC(5,4); break; case 0x41: r=FASTC(5,5); break; case 0x51: r=FASTC(6,5); break;
    case 0x42: r=FASTC(6,6); break; case 0x55: r=FASTC(8,5); break; case 0x52: r=FASTC(8,6); break; case 0x44: r=FASTC(8,8); break;
    case 0x56: r=FASTC(10,5); break; case 0x57: r=FASTC(10,6); break; case 0x53: r=FASTC(10,8); break; case 0x45: r=FASTC(10,10); break;
    case 0x54: r=FASTC(12,10); break; case 0x46: r=FASTC(12,12); break;
    /* 0x0E G24R8: the same depth-stencil data with the stencil in red (a stencil read, tic_stencil_read). Unknown here, it
       bound nothing and the fog pass got stencil 0 everywhere: the Ice Belt lake disappeared in fog */
    case 0x0E: case 0x29: case 0x2A: case 0x2B: r= FD(GL_DEPTH24_STENCIL8,GL_DEPTH_STENCIL,GL_UNSIGNED_INT_24_8,4); break;
    case 0x2F: r= FD(GL_DEPTH_COMPONENT32F,GL_DEPTH_COMPONENT,GL_FLOAT,4); break;
    case 0x30: r= FD(GL_DEPTH32F_STENCIL8,GL_DEPTH_STENCIL,GL_FLOAT_32_UNSIGNED_INT_24_8_REV,8); break;   /* ZF32_X24S8 */
    case 0x3A: r= FD(GL_DEPTH_COMPONENT16,GL_DEPTH_COMPONENT,GL_UNSIGNED_SHORT,2); break;
    case 0x19: r= FD(GL_DEPTH32F_STENCIL8,GL_DEPTH_STENCIL,GL_FLOAT_32_UNSIGNED_INT_24_8_REV,8); break;
    default: r= F(GL_RGBA8,GL_RGBA,GL_UNSIGNED_BYTE,4); r.bpp=0; { static u32 said[4]; int k; for(k=0;k<4&&said[k]!=f+1;k++); if(k==4){ for(k=0;k<4&&said[k];k++); if(k<4){ said[k]=f+1; WARN("gpu: unsupported texture format %x (ignored)\n",f); } } } break;
  }
  if(r.astc && srgb) r.ifmt=GL_SRGB8_ALPHA8;
  if(g_gles){
    int bc= f==0x24? 2 : f==0x25? 3 : f==0x26? 4 : f==0x27? 5 : f==0x28? 6 : f==0x17? 7 : (f==0x10||f==0x11)? 8 : 0;
    int native= (bc>=2&&bc<=4&&g_has_s3tc) || ((bc==5||bc==6)&&g_has_rgtc) || (bc>=7&&g_has_bptc);
    if(bc && !native){ r.dec=(u8)bc; r.ifmt= srgb? GL_SRGB8_ALPHA8 : GL_RGBA8; r.fmt=GL_RGBA; r.type=GL_UNSIGNED_BYTE; }
    /* GLES has no REV 16-bit packed formats, expand to RGBA8 */
    if(f==0x12||f==0x13||f==0x14||f==0x15){ r.dec= f==0x12? 10 : f==0x15? 12 : 11; r.ifmt=GL_RGBA8; r.fmt=GL_RGBA; r.type=GL_UNSIGNED_BYTE; }
    /* native ASTC on Mali/Adreno, upload compressed with all mips */
    if(r.astc && g_has_astc){       for(int k=0;k<14;k++) if(ASTC_BWH[k][0]==r.bw && ASTC_BWH[k][1]==r.bh){ r.ifmt=(srgb? 0x93D0 : 0x93B0)+k; r.astc=0; break; } }
  }
  /* desktop with hw ASTC (Intel Gen9-11 etc): upload compressed too */
  if(!g_gles && r.astc && g_has_astc && !getenv("SWR_ASTC_CPU")){     for(int k=0;k<14;k++) if(ASTC_BWH[k][0]==r.bw && ASTC_BWH[k][1]==r.bh){ r.ifmt=(srgb? 0x93D0 : 0x93B0)+k; r.astc=0; break; } }
  r.is_int= (r.fmt==GL_RGBA_INTEGER||r.fmt==GL_RG_INTEGER||r.fmt==GL_RED_INTEGER);
  return r; }
/* SNORM color targets aren't required to be renderable in GL. If the driver gets them wrong (see
   gl_selftest) store them as half float; transfers still convert to/from the guest's snorm data */
static int g_snorm_fb;

static GlFmt rt_format(u32 f){
  switch(f){
    case 0xC0: return F(GL_RGBA32F,GL_RGBA,GL_FLOAT,16);
    case 0xC2: return F(GL_RGBA32UI,GL_RGBA_INTEGER,GL_UNSIGNED_INT,16);
    case 0xC6: return F(GL_RGBA16,GL_RGBA,GL_UNSIGNED_SHORT,8);
    case 0xC7: return F(g_snorm_fb? GL_RGBA16F : GL_RGBA16_SNORM,GL_RGBA,GL_SHORT,8);
    case 0xCA: case 0xCE: return F(GL_RGBA16F,GL_RGBA,GL_HALF_FLOAT,8);
    case 0xCB: return F(GL_RG32F,GL_RG,GL_FLOAT,8);
    case 0xCD: return F(GL_RG32UI,GL_RG_INTEGER,GL_UNSIGNED_INT,8);
    case 0xCF: case 0xD5: return F(GL_RGBA8,GL_RGBA,GL_UNSIGNED_BYTE,4);
    case 0xD0: case 0xD6: return F(GL_SRGB8_ALPHA8,GL_RGBA,GL_UNSIGNED_BYTE,4);
    case 0xD1: return F(GL_RGB10_A2,GL_RGBA,GL_UNSIGNED_INT_2_10_10_10_REV,4);
    case 0xD7: return F(g_snorm_fb? GL_RGBA16F : GL_RGBA8_SNORM,GL_RGBA,GL_BYTE,4);
    case 0xD9: return F(GL_RGBA8UI,GL_RGBA_INTEGER,GL_UNSIGNED_BYTE,4);
    case 0xDA: return F(GL_RG16,GL_RG,GL_UNSIGNED_SHORT,4);
    case 0xDB: return F(g_snorm_fb? GL_RG16F : GL_RG16_SNORM,GL_RG,GL_SHORT,4);
    case 0xDE: return F(GL_RG16F,GL_RG,GL_HALF_FLOAT,4);
    case 0xE0: return F(GL_R11F_G11F_B10F,GL_RGB,GL_UNSIGNED_INT_10F_11F_11F_REV,4);
    case 0xE4: return F(GL_R32UI,GL_RED_INTEGER,GL_UNSIGNED_INT,4);
    case 0xE5: return F(GL_R32F,GL_RED,GL_FLOAT,4);
    case 0xE8: return F(GL_RGB565,GL_RGB,GL_UNSIGNED_SHORT_5_6_5,2);
    case 0xE9: return F(GL_RGB5_A1,GL_RGBA,GL_UNSIGNED_SHORT_1_5_5_5_REV,2);
    case 0xEA: return F(GL_RG8,GL_RG,GL_UNSIGNED_BYTE,2);
    case 0xEB: return F(g_snorm_fb? GL_RG16F : GL_RG8_SNORM,GL_RG,GL_BYTE,2);
    case 0xEE: return F(GL_R16,GL_RED,GL_UNSIGNED_SHORT,2);
    case 0xF1: return F(GL_R16UI,GL_RED_INTEGER,GL_UNSIGNED_SHORT,2);
    case 0xF2: return F(GL_R16F,GL_RED,GL_HALF_FLOAT,2);
    case 0xF3: return F(GL_R8,GL_RED,GL_UNSIGNED_BYTE,1);
    case 0xF6: return F(GL_R8UI,GL_RED_INTEGER,GL_UNSIGNED_BYTE,1);
    /* integer and signed targets (Ryujinx ColorFormat numbering); 0xED (RG8 uint) was drawn as RGBA8 by Prime 4
       over 13,000 times a session, which drops integer shader output */
    case 0xC1: return F(GL_RGBA32I,GL_RGBA_INTEGER,GL_INT,16);
    case 0xC8: return F(GL_RGBA16I,GL_RGBA_INTEGER,GL_SHORT,8);
    case 0xC9: return F(GL_RGBA16UI,GL_RGBA_INTEGER,GL_UNSIGNED_SHORT,8);
    case 0xCC: return F(GL_RG32I,GL_RG_INTEGER,GL_INT,8);
    case 0xD8: return F(GL_RGBA8I,GL_RGBA_INTEGER,GL_BYTE,4);
    case 0xDC: return F(GL_RG16I,GL_RG_INTEGER,GL_SHORT,4);
    case 0xDD: return F(GL_RG16UI,GL_RG_INTEGER,GL_UNSIGNED_SHORT,4);
    case 0xE3: return F(GL_R32I,GL_RED_INTEGER,GL_INT,4);
    case 0xEC: return F(GL_RG8I,GL_RG_INTEGER,GL_BYTE,2);
    case 0xED: return F(GL_RG8UI,GL_RG_INTEGER,GL_UNSIGNED_BYTE,2);
    case 0xEF: return F(g_snorm_fb? GL_R16F : GL_R16_SNORM,GL_RED,GL_SHORT,2);
    case 0xF0: return F(GL_R16I,GL_RED_INTEGER,GL_SHORT,2);
    case 0xF4: return F(g_snorm_fb? GL_R16F : GL_R8_SNORM,GL_RED,GL_BYTE,1);
    case 0xF5: return F(GL_R8I,GL_RED_INTEGER,GL_BYTE,1);
    /* depth */
    case 0x0A: return FD(GL_DEPTH_COMPONENT32F,GL_DEPTH_COMPONENT,GL_FLOAT,4);
    case 0x13: return FD(GL_DEPTH_COMPONENT16,GL_DEPTH_COMPONENT,GL_UNSIGNED_SHORT,2);
    case 0x14: case 0x15: case 0x16: case 0x18: return FD(GL_DEPTH24_STENCIL8,GL_DEPTH_STENCIL,GL_UNSIGNED_INT_24_8,4);
    case 0x19: return FD(GL_DEPTH32F_STENCIL8,GL_DEPTH_STENCIL,GL_FLOAT_32_UNSIGNED_INT_24_8_REV,8);
  }
  WARN("gpu: unsupported render target format %x\n",f);
  return F(GL_RGBA8,GL_RGBA,GL_UNSIGNED_BYTE,4); }

/* ============================================================ texture cache */
typedef struct Tex {
  u64 gva; u32 w, h, d, levels, target; u32 fkey; GlFmt f;
  u32 bl, bh, bd, pitch; u64 size;
  GLuint id; u64 hash; int is_rt, gpu_written; u32 frame_checked, last_used; GLint swz[4]; u64 tr_last; u32 stable, next_check; u64 video_gen; GLuint view; GLenum view_target; GLint vswz[4]; u32 wgen, crop_gen, nup, agen, apend; int abase; u64 wtick; GLuint sview, sview_src, iview, iview_src; GLenum iview_fmt; GLuint rb_pbo; GLsync rb_fence; u32 rb_w, rb_h, rb_frame, rb_streak; const u8* rb_ptr; struct Tex* crop; struct Tex* lay; struct Tex* vol; int skipclr, zero3d; u64 alias; u64 shash; u32 tfull, dgen; u64* slh; u64 slb; u32 nsl, slz, slcur, sl_lbh, sl_lbd, sl_rowb, sl_th; u32 dyn_refreshes; u8 atmo; u32 prov_stable; u8 prov; u32 prov_slow_n, defer_n;
  GLuint pre; u32 pre_wgen, pre_w, pre_h; int pre_lv;   /* box-averaged copy for downsampling reads at a high resolution scale */
  struct Tex* next;
  u32 lsig[16];   /* layered_from_rts: each level's source signature at its last copy */
  u32 rmin_seen;   /* bind_textures: 1 + the lowest resident mip its TIC last gave (0: not bound yet) */
} Tex;
#define TEXH 4096
static Tex* texh[TEXH]; static u32 g_frame;

static u32 hkey(u64 a){ return (u32)((a>>8)^(a>>20))&(TEXH-1); }
/* GPU thread time per category, for performance.txt */
enum { TM_SH, TM_SHREADY, TM_STATE, TM_TEX, TM_BUF, TM_DRAW, TM_SWAP, TM_CB, TM_GB, TM_N };
static u64 g_tm[TM_N], g_tmp[TM_N]; static u64 st_sh_new;
#define TM(k_,code_) do{ u64 t_=plat_ns(); code_; g_tm[k_]+=plat_ns()-t_; }while(0)

/* full size of a bl texture, all layers and mips */
static u64 bl_level_size(u32 w, u32 h, u32 d, const GlFmt* f, u32 bh, u32 bd, u32 level, u32* out_bh){
  u32 lw=w>>level, lh=h>>level, ld=d>>level; if(!lw) lw=1; if(!lh) lh=1; if(!ld) ld=1;
  u32 tw=(lw+f->bw-1)/f->bw, th=(lh+f->bh-1)/f->bh; u32 rowb=tw*f->bpp;
  u32 gx=(rowb+63)/64, gy=(th+7)/8;
  u32 b=bh; while(b>0 && gy<=(1u<<(b-1))) b--;
  u32 bdd=bd; while(bdd>0 && ld<=(1u<<(bdd-1))) bdd--;
  if(out_bh) *out_bh=b;
  u64 gys=((gy+(1u<<b)-1)>>b)<<b; u64 lds=((ld+(1u<<bdd)-1)>>bdd)<<bdd;
  return (u64)gx*gys*lds*512; }
extern void astc_decode_image(const u8* src, u32 w, u32 h, u32 bw, u32 bh, u8* dst);

/* hack for SMO's Cap Kingdom sea: the VS offsets the surface by (h-0.5)*k using an R16F heightmap that's
   still all zeros at this point (haven't found what writes it). zeros push the sea up into the sky, 0.5 is
   neutral. only applied while the memory really is all zero */
static void mb_reset(void);

static int tex_zero_height_fix(Tex* t){
  static int off=-1; if(off<0) off=getenv("SWR_NO_SEA_FIX")!=NULL; if(off) return 0;
  if((t->fkey&0x7FFFF)!=0x7ff9b || t->is_rt || t->target!=GL_TEXTURE_2D || t->levels<6 || t->w!=t->h || t->w<256 || (t->w&(t->w-1)) || !t->size) return 0;
  const u8* p=gmem_ptr(t->gva,t->size); if(!p) return 0;
  const u64* q=(const u64*)p; for(u64 k=0;k<t->size/8;k++) if(q[k]) return 0;
  u16* half=malloc((size_t)t->w*t->h*2); if(!half) return 0; for(u64 k=0;k<(u64)t->w*t->h;k++) half[k]=0x3800;
  glBindTexture(GL_TEXTURE_2D,t->id); glPixelStorei(GL_UNPACK_ALIGNMENT,1); glPixelStorei(GL_UNPACK_ROW_LENGTH,0);
  for(u32 l=0;l<t->levels;l++){ u32 lw=t->w>>l, lh=t->h>>l; if(!lw) lw=1; if(!lh) lh=1; glTexSubImage2D(GL_TEXTURE_2D,l,0,0,lw,lh,GL_RED,GL_HALF_FLOAT,half); }
  free(half); mb_reset();
  { static int said; if(said<8){ said++; LOG("gpu: R16F heightmap %ux%u at %llx is all zero: filled with neutral height 0.5 (sea workaround, SWR_NO_SEA_FIX=1 disables)\n",t->w,t->h,(unsigned long long)t->gva); } }
  return 1; }

/* Render-thread scratch storage. Queued GL uploads copy client data before
   returning; direct GL uploads consume it before returning. Oversize requests
   stay temporary so a rare huge texture does not permanently retain memory. */
typedef struct {u8*data;u64 capacity;} UploadScratch;
static UploadScratch upload_linear,upload_source,upload_decoded;
static u64 upload_allocations;
static u8* upload_buffer(UploadScratch*b,u64 n){
  if(!n)n=1;
  static int noscr=-1; if(noscr<0) noscr=getenv("SWR_NO_UPLOAD_SCRATCH")!=NULL;
  if(n>16ull*1024*1024 || noscr){upload_allocations++;return malloc((size_t)n);}
  if(n>b->capacity){u8*p=realloc(b->data,(size_t)n);upload_allocations++;if(!p)return NULL;b->data=p;b->capacity=n;}
  return b->data;
}
static void upload_release(UploadScratch*b,u8*p){if(p!=b->data)free(p);}

/* ---- parallel for (from SwitchRecomp v185): texture loads are deswizzled by row ranges over the CPU cores.
   one job per call; a thread only takes the job under the lock while it is published, and the caller waits
   for every thread that took it, so a late thread never touches the next job. ini texture_threads: 0 = auto
   (cores-1, at most 7 helpers), 1 = off (the old single-thread unpack), N = N threads. SWR_DECODE_THREADS
   overrides for tests */
typedef void (*PfFn)(void* c, u32 a, u32 b);
typedef struct { PfFn fn; void* ctx; u32 n, ch, refs; volatile u32 next; } PfJob;
static struct { PMutex lk; PCond cv, dn; PfJob* job; u32 gen; int nth, init; } g_pf;
static void pf_work(PfJob* j){ for(;;){ u32 a=__atomic_fetch_add(&j->next,j->ch,__ATOMIC_ACQ_REL); if(a>=j->n) break; u32 b=a+j->ch; if(b>j->n) b=j->n; j->fn(j->ctx,a,b); } }
static void pf_thread(void* arg){ (void)arg; u32 seen=0;
  for(;;){ pm_lock(&g_pf.lk); while(g_pf.gen==seen) pc_wait(&g_pf.cv,&g_pf.lk,1000000000ll);
    seen=g_pf.gen; PfJob* j=g_pf.job; if(!j){ pm_unlock(&g_pf.lk); continue; } j->refs++; pm_unlock(&g_pf.lk);
    pf_work(j);
    pm_lock(&g_pf.lk); if(!--j->refs) pc_broadcast(&g_pf.dn); pm_unlock(&g_pf.lk); } }
static void pf_run(PfFn fn, void* ctx, u32 n, u32 min_par){
  if(!g_pf.init){ g_pf.init=1; pm_init(&g_pf.lk); pc_init(&g_pf.cv); pc_init(&g_pf.dn);
    extern int plat_ncpu(void); extern int g_opt_tex_threads; int nc=plat_ncpu(); g_pf.nth= nc>1? nc-1 : 0; if(g_pf.nth>7) g_pf.nth=7;
    if(g_opt_tex_threads>0) g_pf.nth=g_opt_tex_threads-1;
    const char* e=getenv("SWR_DECODE_THREADS"); if(e) g_pf.nth=atoi(e)-1;
    if(g_pf.nth<0) g_pf.nth=0; if(g_pf.nth>15) g_pf.nth=15;
    int ok=0; for(int i=0;i<g_pf.nth;i++) if(!plat_thread(pf_thread,NULL,1u<<20)) ok++; g_pf.nth=ok;
    LOG("textures: %d thread(s) deswizzle texture loads\n",g_pf.nth+1); }
  if(!g_pf.nth || n<min_par){ fn(ctx,0,n); return; }
  PfJob j; j.fn=fn; j.ctx=ctx; j.n=n; j.ch=n/((u32)(g_pf.nth+1)*4); if(!j.ch) j.ch=1; j.refs=0; j.next=0;
  pm_lock(&g_pf.lk); g_pf.job=&j; g_pf.gen++; pc_broadcast(&g_pf.cv); pm_unlock(&g_pf.lk);
  pf_work(&j);
  pm_lock(&g_pf.lk); g_pf.job=NULL; while(j.refs) pc_wait(&g_pf.dn,&g_pf.lk,1000000000ll); pm_unlock(&g_pf.lk); }
typedef struct { u8* lin; const u8* src; u64 lsz; u32 rowb, th, lbh, lbd; } DsJob;
/* ASTC decoded on the GPU thread (small levels, single-level textures like Prime 4's 1600x900 screen images: 22 ms on
   one thread) is split into stripes of block rows over the texture threads */
typedef struct { const u8* src; u32 w, h, bw, bh; u8* dst; } AstcJob;
static void astc_rows(void* c, u32 a, u32 b){ AstcJob* j=c; u32 bx=(j->w+j->bw-1)/j->bw; u32 y0=a*j->bh, y1=b*j->bh; if(y1>j->h) y1=j->h; if(y0>=y1) return;
  astc_decode_image(j->src+(u64)a*bx*16,j->w,y1-y0,j->bw,j->bh,j->dst+(u64)y0*j->w*4); }
static void astc_decode_par(const u8* src, u32 w, u32 h, u32 bw, u32 bh, u8* dst){
  AstcJob j={src,w,h,bw,bh,dst}; u32 by=(h+bh-1)/bh; pf_run(astc_rows,&j,by,(u32)(by>16 && (u64)w*h>=65536? 8 : by+1)); }
/* ASTC textures decode in the background. This GPU has no ASTC: the driver decoded them on the GL thread (20-90 ms
   per texture) and our decoder took as long on the GPU thread, and with Prime 4 streaming textures in as the camera
   turns every GPU fence the game waited on became a hitch of up to 300 ms. Now the small mip levels (128 px and less)
   decode at once and the texture shows from those, the large levels decode on a few threads and get uploaded at the
   next frames (a short blur instead of a stall). SWR_ASTC_SYNC=1 decodes everything at once */
typedef struct AJob { struct AJob* next; struct AJob* anext; Tex* t; u32 gen, level, layer, w, h, bw, bh; u8* src; u8* dst; int done; } AJob;
static struct { PMutex lk; PCond cv; AJob* todo; AJob** todo_tail; AJob* all; int init, nth; } g_aj;
static void aj_thread(void* arg){ (void)arg;
  for(;;){ pm_lock(&g_aj.lk); while(!g_aj.todo) pc_wait(&g_aj.cv,&g_aj.lk,1000000000ll);
    AJob* j=g_aj.todo; g_aj.todo=j->next; if(!g_aj.todo) g_aj.todo_tail=&g_aj.todo; pm_unlock(&g_aj.lk);
    u8* d=malloc((size_t)j->w*j->h*4+64); if(d) astc_decode_image(j->src,j->w,j->h,j->bw,j->bh,d);
    pm_lock(&g_aj.lk); j->dst=d; j->done=1; pm_unlock(&g_aj.lk); } }
static int aj_on(void){
  if(!g_aj.init){ g_aj.init=1; if(getenv("SWR_ASTC_SYNC")) return 0;
    pm_init(&g_aj.lk); pc_init(&g_aj.cv); g_aj.todo_tail=&g_aj.todo; extern int plat_ncpu(void); int n=plat_ncpu()/2; if(n<2) n=2; if(n>6) n=6;
    for(int i=0;i<n;i++) if(!plat_thread(aj_thread,NULL,1u<<20)) g_aj.nth++;
    LOG("textures: ASTC decodes in the background (%d threads)\n",g_aj.nth); }
  return g_aj.nth>0; }
static void aj_push(Tex* t, u32 level, u32 layer, u32 w, u32 h, u32 bw, u32 bh, const u8* lin, size_t n){
  AJob* j=calloc(1,sizeof *j); j->src=malloc(n); if(!j->src){ free(j); return; } memcpy(j->src,lin,n);
  j->t=t; j->gen=t->agen; j->level=level; j->layer=layer; j->w=w; j->h=h; j->bw=bw; j->bh=bh; t->apend++;
  pm_lock(&g_aj.lk); j->anext=g_aj.all; g_aj.all=j; *g_aj.todo_tail=j; g_aj.todo_tail=&j->next; pc_signal(&g_aj.cv); pm_unlock(&g_aj.lk); }
/* a texture going away or getting new data: its pending levels are dropped */
static void aj_forget(Tex* t){ if(!g_aj.nth || !t->apend) return;
  pm_lock(&g_aj.lk); for(AJob* j=g_aj.all;j;j=j->anext) if(j->t==t) j->t=NULL; pm_unlock(&g_aj.lk); t->apend=0; }
/* buffer-storage entry points for the mapped upload buffers below */
static PFNGLBUFFERSTORAGEPROC p_u2bs; static PFNGLMAPBUFFERRANGEPROC p_u2map; static PFNGLFENCESYNCPROC p_u2fs; static PFNGLCLIENTWAITSYNCPROC p_u2cws; static PFNGLDELETESYNCPROC p_u2ds;
static int u2_procs(void){ if(!p_u2bs){ p_u2bs=(PFNGLBUFFERSTORAGEPROC)backend_gl_proc("glBufferStorage"); p_u2map=(PFNGLMAPBUFFERRANGEPROC)backend_gl_proc("glMapBufferRange");
    p_u2fs=(PFNGLFENCESYNCPROC)backend_gl_proc("glFenceSync"); p_u2cws=(PFNGLCLIENTWAITSYNCPROC)backend_gl_proc("glClientWaitSync"); p_u2ds=(PFNGLDELETESYNCPROC)backend_gl_proc("glDeleteSync"); }
  return p_u2bs && p_u2map && p_u2fs && p_u2cws && p_u2ds; }
/* GPU thread, once a frame: upload what finished, up to a budget so a burst doesn't become the hitch */
static void aj_drain(void){
  if(!g_aj.nth) return;
  u64 budget=48ull<<20, used=0; AJob* fin=NULL;
  pm_lock(&g_aj.lk); for(AJob** pp=&g_aj.all;*pp;){ AJob* j=*pp; u64 n=((u64)j->w*j->h*4+255)&~255ull;
      if(j->done && (!j->t || used+n<=budget || !used)){ *pp=j->anext; j->anext=fin; fin=j; if(j->t) used+=n; } else pp=&j->anext; }
  pm_unlock(&g_aj.lk);
  for(AJob* j=fin;j;){ AJob* nx=j->anext; Tex* t=j->t;
    if(t && j->dst && j->gen==t->agen){ glBindTexture(t->target,t->id); glPixelStorei(GL_UNPACK_ALIGNMENT,1); glPixelStorei(GL_UNPACK_ROW_LENGTH,0);
      const void* px=j->dst;
      if(t->target==GL_TEXTURE_2D) glTexSubImage2D(GL_TEXTURE_2D,(GLint)j->level,0,0,(GLsizei)j->w,(GLsizei)j->h,GL_RGBA,GL_UNSIGNED_BYTE,px);
      else glTexSubImage3D(t->target,(GLint)j->level,0,0,(GLint)j->layer,(GLsizei)j->w,(GLsizei)j->h,1,GL_RGBA,GL_UNSIGNED_BYTE,px);
      if(t->apend) t->apend--;
      /* show the finest level that is in now (levels arrive in any order: base = the largest contiguous run from the bottom;
         arrays switch to the full chain once every layer is in) */
      if(!t->apend) glTexParameteri(t->target,GL_TEXTURE_BASE_LEVEL,0);
      else if(t->target==GL_TEXTURE_2D && j->level+1==(u32)t->abase){ t->abase=(int)j->level; glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_BASE_LEVEL,t->abase); } }
    free(j->src); free(j->dst); free(j); j=nx; }
  }

static void ds_rows(void* c, u32 a, u32 b){ DsJob* j=c; deswizzle_rows(j->lin,j->rowb,j->src,j->lsz,j->th,j->lbh,j->lbd,a,b); }

static u64 tex_stage_totals[5];
static int g_upload_direct=1;   /* SWR_UPLOAD_COPY=1 restores the scratch copy (A/B) */
/* Compressed texture uploads go through a persistently mapped ring (8 slots of 8 MB, each guarded by a fence): uploading
   from client memory made the driver stall the GL thread 20-85 ms per texture while Prime 4 streamed textures in as
   the camera turned, and every fence wait behind it became a hitch. From a buffer the driver copies on the GPU.
   Measured slower on radeonsi (whole runs at 25-125 ms frames), so opt-in: SWR_UPLOAD_RING=1 */
#define UR_SLOTS 8
#define UR_SLOT (8u<<20)
static GLuint g_ur2; static u8* g_ur2_ptr; static GLsync g_ur2_f[UR_SLOTS]; static u32 g_ur2_slot, g_ur2_off; static int g_ur2_state;
/* room for n bytes, returns the offset or ~0u */
static u32 ur2_alloc(u32 n){
  if(g_ur2_state<0 || n>UR_SLOT) return ~0u;
  if(!g_ur2_state){ g_ur2_state=-1; if(!getenv("SWR_UPLOAD_RING") || g_gles) return ~0u;
    if(!u2_procs()) return ~0u;
    glGenBuffers(1,&g_ur2); glBindBuffer(GL_PIXEL_UNPACK_BUFFER,g_ur2);
    p_u2bs(GL_PIXEL_UNPACK_BUFFER,(GLsizeiptr)UR_SLOTS*UR_SLOT,NULL,GL_MAP_WRITE_BIT|GL_MAP_PERSISTENT_BIT|GL_MAP_COHERENT_BIT);
    g_ur2_ptr=(u8*)p_u2map(GL_PIXEL_UNPACK_BUFFER,0,(GLsizeiptr)UR_SLOTS*UR_SLOT,GL_MAP_WRITE_BIT|GL_MAP_PERSISTENT_BIT|GL_MAP_COHERENT_BIT);
    glBindBuffer(GL_PIXEL_UNPACK_BUFFER,0);
    if(!g_ur2_ptr) return ~0u;
    g_ur2_state=1; LOG("gpu: compressed textures upload through a %u MB ring\n",(UR_SLOTS*UR_SLOT)>>20); }
  if(g_ur2_off+n>UR_SLOT){   /* next slot: fence the one we leave, the next must be done */
    u32 nx=(g_ur2_slot+1)%UR_SLOTS;
    if(g_ur2_f[nx]){ GLenum r=p_u2cws(g_ur2_f[nx],0,0); if(r!=GL_ALREADY_SIGNALED && r!=GL_CONDITION_SATISFIED) return ~0u; p_u2ds(g_ur2_f[nx]); g_ur2_f[nx]=0; }
    g_ur2_f[g_ur2_slot]=p_u2fs(GL_SYNC_GPU_COMMANDS_COMPLETE,0); g_ur2_slot=nx; g_ur2_off=0; }
  u32 o=g_ur2_slot*UR_SLOT+g_ur2_off; g_ur2_off=(g_ur2_off+n+255)&~255u; return o; }

/* Big uploads (the 173-363 MB lighting volumes a new area streams in, seven at once): unpacked straight into a mapped
   pixel buffer and uploaded from there. From client memory the GL queue copied the whole texture into its ring (43 ms of
   the 72 for 173 MB, on the GPU thread the game waits for) and the driver copied it again on the GL thread (25 ms); from a
   buffer the driver only queues a GPU copy. Two buffers, each reused once the GPU is done with its last upload, freed
   after 20 s unused (up to 2 x 368 MB of mapped memory otherwise). SWR_NO_BIG_PBO=1: off */
#define BP_MIN (16ull<<20)
static struct { GLuint b; u8* p; u64 cap, last; GLsync f; } g_bp[2]; static int g_bp_on, g_bp_next;
static void bp_free(int k){ if(g_bp[k].f){ p_u2ds(g_bp[k].f); g_bp[k].f=0; } if(g_bp[k].b) glDeleteBuffers(1,&g_bp[k].b); g_bp[k].b=0; g_bp[k].p=NULL; g_bp[k].cap=0; }
/* GL_NV_texture_compression_vtc (NVIDIA): an S3TC texture with depth is stored as 4x4x4 blocks, each the four slices'
   4x4 blocks one after another (x, then y, then groups of four slices), not slice after slice as the Switch and Mesa
   have it. Uploaded as they are, Prime 4's lighting volumes (1408x256x1008 BC1) were scrambled across every four
   slices: the arm cannon and whatever the volumes light black, rainbow noise where the scene read them. So on such a
   driver the blocks are put in that order first. SWR_NO_VTC=1: off */
static int g_vtc;
static int vtc_fmt(GLenum f){ return (f>=0x83F0 && f<=0x83F3) || (f>=0x8C4C && f<=0x8C4F); }   /* S3TC DXT1-5, sRGB too */
static void vtc_order(const u8* in, u8* out, u32 tw, u32 th, u32 d, u32 bpb){   /* tw x th blocks a slice, bpb bytes a block */
  size_t slice=(size_t)tw*th*bpb, o=0;
  for(u32 z0=0;z0<d;z0+=4){ u32 nz= d-z0<4? d-z0 : 4;
    for(u32 y=0;y<th;y++) for(u32 x=0;x<tw;x++) for(u32 k=0;k<nz;k++){ memcpy(out+o,in+(size_t)(z0+k)*slice+((size_t)y*tw+x)*bpb,bpb); o+=bpb; } } }
static u8* bp_get(u64 n, int* slot){
  if(!g_bp_on){ g_bp_on=-1; if(g_gles || getenv("SWR_NO_BIG_PBO")) return NULL;
    if(!u2_procs()) return NULL;
    g_bp_on=1; }
  if(g_bp_on<0 || n>(1ull<<30)) return NULL;
  int k=g_bp_next; g_bp_next^=1;
  if(g_bp[k].f){ p_u2cws(g_bp[k].f,GL_SYNC_FLUSH_COMMANDS_BIT,2000000000ull); p_u2ds(g_bp[k].f); g_bp[k].f=0; }
  if(g_bp[k].cap<n){ bp_free(k); u64 cap=(n+(16ull<<20)-1)&~((16ull<<20)-1); const GLbitfield fl=GL_MAP_WRITE_BIT|GL_MAP_PERSISTENT_BIT|GL_MAP_COHERENT_BIT;
    glGenBuffers(1,&g_bp[k].b); glBindBuffer(GL_PIXEL_UNPACK_BUFFER,g_bp[k].b); p_u2bs(GL_PIXEL_UNPACK_BUFFER,(GLsizeiptr)cap,NULL,fl);
    g_bp[k].p=(u8*)p_u2map(GL_PIXEL_UNPACK_BUFFER,0,(GLsizeiptr)cap,fl); glBindBuffer(GL_PIXEL_UNPACK_BUFFER,0);
    if(!g_bp[k].p){ bp_free(k); static int said; if(!said){ said=1; LOG("gpu: no %llu MB upload buffer: big textures upload the old way\n",(unsigned long long)(cap>>20)); } return NULL; }
    g_bp[k].cap=cap; static int said; if(said<4){ said++; LOG("gpu: big textures upload through a %llu MB mapped buffer\n",(unsigned long long)(cap>>20)); } }
  g_bp[k].last=plat_ns(); *slot=k; return g_bp[k].p; }
static void bp_done(int k){ g_bp[k].f=p_u2fs(GL_SYNC_GPU_COMMANDS_COMPLETE,0); }
static void bp_trim(void){ if(g_bp_on<=0) return; u64 now=plat_ns(); for(int k=0;k<2;k++) if(g_bp[k].b && now-g_bp[k].last>20000000000ull) bp_free(k); }
/* a big non-contiguous level read from guest memory in 1 MB pieces over the texture threads (12 ms for 173 MB on one) */
extern volatile int g_cs_any; void cs_mem_need(u64 a, u64 n);
typedef struct { u8* dst; u64 gva, size; } GrJob;
static void gr_rows(void* c, u32 a, u32 b){ GrJob* j=c; u64 o=(u64)a<<20, e=(u64)b<<20; if(e>j->size) e=j->size;
  while(o<e){ u64 g=j->gva+o, n=0x1000-(g&0xFFF); if(n>e-o) n=e-o; u64 cpu=gmmu_translate(g); if(cpu) memcpy(j->dst+o,GP(cpu),n); else memset(j->dst+o,0,n); o+=n; } }
static void gmem_read_par(u64 gva, u8* dst, u64 size){ if(g_cs_any) cs_mem_need(gva,size); GrJob j={dst,gva,size}; pf_run(gr_rows,&j,(u32)((size+(1u<<20)-1)>>20),8); }
static inline void lin_rel(u8* lin, int bps){ if(bps<0) upload_release(&upload_linear,lin); }
#include "astc_gl.inc"
static u64 g_upl_t0;
static u64 st_tchk_ns, st_tupl_ns, st_tb_lookup, st_tb_samp, st_tb_rest, st_tb_bind, st_tb_crop, st_tb_lay, st_tb_vol, st_tb_pre;   /* texture time split: change-check hashing, uploads */
/* any nonzero byte, 64 at a time. A 3D texture's memory is checked for data before it is uploaded (an empty one isn't
   bound, zero3d); byte by byte, Prime 4's 150 MB volumes took about 100 ms of an area load on the GPU thread */
static int mem_nonzero(const u8* p, u64 n){ u64 i=0;
  for(;i<n && ((uintptr_t)(p+i)&7);i++) if(p[i]) return 1;
  for(;i+64<=n;i+=64){ const u64* q=(const u64*)(p+i); if(q[0]|q[1]|q[2]|q[3]|q[4]|q[5]|q[6]|q[7]) return 1; }
  for(;i<n;i++) if(p[i]) return 1;
  return 0; }
static u64 st_zero3d_skip, st_zero3d_bytes;
static int tex_atmo(const Tex* t){ return t->atmo; }   /* build 10: the flag tex_create sets (covers CPU, compute and driver decode modes) */
/* build 31 (Sol Valley sky-cube evidence, 2026-12-26 session log): the atmo cube at 58f3d3200 uploaded all-8-levels
   BLACK at t=104, was bound as the sky (cube-bind tsc lines, frames 7509-9069 ~ t=130-157) while the GPU still held
   the black upload, and the game's real data arrived only with a full RE-CREATE of the same address at t=763/894
   (fmt 24955, mean byte 141.17 max 255). The dyn-refresh never fired because the game never wrote the LIVE texture:
   it freed and re-created it. These markers name every cube that decodes black at upload and report when the same
   address later comes back with content, so an F5 session can correlate the exact sky-broken moment with the black
   window. Capped at 16 addresses, no behavior change, CPU-decoded path only. */
typedef struct { u64 gva; u8 said; } ABlackCube;
static ABlackCube g_blackcube[16]; static int g_nblackcube;
static int g_blackcube_find(u64 gva){ for(int i=0;i<g_nblackcube;i++) if(g_blackcube[i].gva==gva) return i; return -1; }
static void tex_upload_(Tex* t);
static void tex_upload(Tex* t){ u64 t0=plat_ns(); tex_upload_(t); st_tupl_ns+=plat_ns()-t0; }
static void tex_upload_(Tex* t){ if(!g_upl_t0) g_upl_t0=plat_ns(); st_tex_up+=t->size; u64 upload_start=plat_ns(), upload_read_ns=0, upload_unpack_ns=0, upload_decode_ns=0, upload_driver_ns=0, upload_stage;
  if(tex_zero_height_fix(t)) return;
  t->agen++; aj_forget(t); int a_async=0;
  /* ASTC arrays: the leading levels over 32x32 of every layer decode in the background as well (Prime 4 streams
     256x256x64 and 512x512x16 arrays while you walk: 10-25 ms each on this thread, a hitch per texture) */
  int a_arr=0; { static int gall=-1; if(gall<0) gall=getenv("SWR_ASTC_SPLIT")==NULL; if(t->f.astc && t->target==GL_TEXTURE_2D_ARRAY && t->levels>1 && (!astc_gpu_on() || !gall) && aj_on()){ while(a_arr+1<(int)t->levels && (u64)(t->w>>a_arr)*(t->h>>a_arr)>32u*32u) a_arr++; }   /* each layer of a level is its own job: down to 64x64, a layer is small enough that only the job count matters */ }
  { static int said; t->nup++; if(said<4000 && getenv("SWR_TRACE_UPLOADS") && plat_ns()-g_upl_t0>(u64)atoi(getenv("SWR_TRACE_UPLOADS"))*1000000000ull){ said++; LOG("texture upload %ux%ux%u levels %u fkey %x %llu KB (upload %u)\n",t->w,t->h,t->d,t->levels,t->fkey,(unsigned long long)t->size>>10,t->nup); } }
  { static int e=-1; if(e<0){ e=getenv("SWR_UPLOAD_COPY")!=NULL; if(e) g_upload_direct=0; } }
  const GlFmt* f=&t->f;
  u32 layers= t->target==GL_TEXTURE_3D? 1 : t->d;
  u32 depth3d= t->target==GL_TEXTURE_3D? t->d : 1;
  u64 layer_size=0; for(u32 l=0;l<t->levels;l++) layer_size+=bl_level_size(t->w,t->h,depth3d,f,t->bh,t->bd,l,NULL);
  if(t->bl && layers>1){ u64 al=512ull<<t->bh; layer_size=(layer_size+al-1)/al*al; }
  glBindTexture(t->target,t->id);
  glPixelStorei(GL_UNPACK_ALIGNMENT,1); glPixelStorei(GL_UNPACK_ROW_LENGTH,0);
  int was_zero3d= t->target==GL_TEXTURE_3D? t->zero3d : 0; (void)was_zero3d;
  if(t->target==GL_TEXTURE_3D) t->zero3d=1;
  { /* SWR_TRACE_ARRAY=1: for array textures, where each layer is read from and how much of it holds data */
    static int tr=-1; if(tr<0) tr=getenv("SWR_TRACE_ARRAY")!=NULL;
    if(tr && layers>1){ u64 lv0=bl_level_size(t->w,t->h,depth3d,f,t->bh,t->bd,0,NULL);
      LOG("array %ux%ux%u at %llx fkey %x: %u levels, block %ux%u, bh %u, level 0 %llu bytes, layer stride %llu\n",t->w,t->h,t->d,(unsigned long long)t->gva,t->fkey,t->levels,f->bw,f->bh,t->bh,(unsigned long long)lv0,(unsigned long long)layer_size);
      for(u32 L=0;L<layers && L<8;L++){ u64 nz=0, n=0; for(u64 k=0;k<lv0;k+=4096){ u32 v=0; gmem_read(t->gva+L*layer_size+k,&v,4); n++; if(v) nz++; }
        LOG("  layer %u at +%llx: %llu of %llu samples nonzero\n",L,(unsigned long long)(L*layer_size),(unsigned long long)nz,(unsigned long long)n); } } }
  for(u32 layer=0;layer<layers;layer++){
    u64 off=layer*layer_size;
    for(u32 l=0;l<t->levels;l++){
      u32 lw=t->w>>l, lh=t->h>>l, ld=depth3d>>l; if(!lw) lw=1; if(!lh) lh=1; if(!ld) ld=1;
      u32 tw=(lw+f->bw-1)/f->bw, th=(lh+f->bh-1)/f->bh; u32 rowb=tw*f->bpp; u32 lbh;
      u64 lsz= t->bl? bl_level_size(t->w,t->h,depth3d,f,t->bh,t->bd,l,&lbh) : (u64)t->pitch*th;
      u64 lin_size=(u64)rowb*th*ld; int bps=-1; u8* lin= lin_size>=BP_MIN && !f->astc && !f->dec? bp_get(lin_size,&bps) : NULL; if(!lin) lin=upload_buffer(&upload_linear,lin_size);
      /* unpack straight from guest memory when the range is contiguous (it almost always is): this used to
         copy the whole level into a scratch buffer first, about a third of all upload time */
      u8* direct= g_upload_direct? gmem_ptr(t->gva+off,lsz) : NULL;
      u8* src= direct? direct : upload_buffer(&upload_source,lsz);
      if(!lin || !src){ lin_rel(lin,bps); if(!direct) upload_release(&upload_source,src); static int said; if(said<4){ said++; LOG("gpu: out of memory uploading texture %ux%ux%u (%llu MB): skipped\n",t->w,t->h,t->d,(unsigned long long)(lsz>>20)); } off+= t->bl? lsz : (u64)t->pitch*th; continue; }
      upload_stage=plat_ns(); if(!direct){ if(lsz>=BP_MIN) gmem_read_par(t->gva+off,src,lsz); else gmem_read(t->gva+off,src,lsz); } upload_read_ns+=plat_ns()-upload_stage;
      if(t->target==GL_TEXTURE_3D && t->zero3d){ if(mem_nonzero(src,lsz)) t->zero3d=0;
        /* nothing in memory yet: an empty 3D texture isn't bound (zero3d), so its zeros aren't unpacked and sent (Prime 4
           loads six such volumes of 75-150 MB at once when an area starts, which kept the GL thread busy for the frames
           after). It is cleared on the GPU instead, so it matches memory when bricks arrive and only those are uploaded
           (slab_poll). Compressed formats can't be cleared: they upload as before. SWR_UPLOAD_ZERO3D=1: upload them too */
        static int up0=-1; static PFNGLCLEARTEXIMAGEPROC p_z3; if(up0<0){ up0=getenv("SWR_UPLOAD_ZERO3D")!=NULL; p_z3=(PFNGLCLEARTEXIMAGEPROC)backend_gl_proc("glClearTexImage"); }
        if(t->zero3d && p_z3 && !f->compressed && !f->astc && !f->dec && t->levels==1 && !up0){
          p_z3(t->id,0,f->fmt,f->type,NULL); st_zero3d_skip++; st_zero3d_bytes+=lsz;
          { static int said; if(said<8){ said++; LOG("gpu: 3D texture %ux%ux%u at %llx (%llu MB) is empty in memory: cleared on the GPU instead of uploaded\n",t->w,t->h,t->d,(unsigned long long)t->gva,(unsigned long long)(lsz>>20)); } }
          lin_rel(lin,bps); if(!direct) upload_release(&upload_source,src); off+= t->bl? lsz : (u64)t->pitch*th; continue; }
        if(!t->zero3d && was_zero3d){ static int said; if(said<16){ said++; LOG("gpu: 3D texture %ux%ux%u at %llx got its data in memory (frame %u)\n",t->w,t->h,t->d,(unsigned long long)t->gva,g_frame); } } }
      upload_stage=plat_ns();
      if(t->bl){ u32 lbd=t->bd; while(lbd>0 && ld<=(1u<<(lbd-1))) lbd--;   /* 3D: block depth (LUTs) */
        DsJob dj={lin,src,lsz,rowb,th,lbh,lbd}; pf_run(ds_rows,&dj,ld*th,(u32)((256u<<10)/(rowb? rowb : 1))); }   /* split when the level is 256 KB or more */
      else { for(u32 y=0;y<th;y++) memcpy(lin+(u64)y*rowb,src+(u64)y*t->pitch,rowb); }
      upload_unpack_ns+=plat_ns()-upload_stage; upload_stage=plat_ns();
      const u8* up=lin; u8* dec=NULL;
      /* the large levels of an ASTC texture decode in the background even with the GPU decoder (2026-11-22): an area load
         brings 117 MB of ASTC at once, 450 MB of pixels, and the GPU decoder took 250-290 ms of GPU time for it in one
         frame (the swap after it: VRAM +1 GB, the GPU at 98%). The small levels still decode here, so the texture shows at
         once and its sharp levels follow over the next frames (aj_drain). OFF by default: the sharp levels came 0.5 s late on
         average and 1.4 s at worst, soft textures (glass) the player saw, and the load still took 124 ms. SWR_ASTC_SPLIT=1: on */
      static int gpu_all=-1; if(gpu_all<0) gpu_all=getenv("SWR_ASTC_SPLIT")==NULL;
      int go_async= !gpu_all && ((f->astc && t->target==GL_TEXTURE_2D && layers==1 && l+1<t->levels && a_async==(int)l && (u64)lw*lh>128u*128u && aj_on()) || (int)l<a_arr);
      if(f->astc && t->target!=GL_TEXTURE_1D && astc_gpu_on() && !go_async && !tex_atmo(t)){   /* decoded on the GPU into a pixel buffer, filled from it at once (astc_gl.inc) */
        astc_gpu_decode(lin,lw,lh,t->target==GL_TEXTURE_3D? ld : 1,f->bw,f->bh);
        upload_decode_ns+=plat_ns()-upload_stage; upload_stage=plat_ns();
        if(t->target==GL_TEXTURE_2D) glTexSubImage2D(GL_TEXTURE_2D,l,0,0,lw,lh,GL_RGBA,GL_UNSIGNED_BYTE,NULL);
        else if(t->target==GL_TEXTURE_2D_ARRAY || t->target==GL_TEXTURE_CUBE_MAP_ARRAY) glTexSubImage3D(t->target,l,0,0,layer,lw,lh,1,GL_RGBA,GL_UNSIGNED_BYTE,NULL);
        else if(t->target==GL_TEXTURE_CUBE_MAP) glTexSubImage2D(GL_TEXTURE_CUBE_MAP_POSITIVE_X+layer,l,0,0,lw,lh,GL_RGBA,GL_UNSIGNED_BYTE,NULL);
        else if(t->target==GL_TEXTURE_3D) glTexSubImage3D(GL_TEXTURE_3D,l,0,0,0,lw,lh,ld,GL_RGBA,GL_UNSIGNED_BYTE,NULL);
        glBindBuffer(GL_PIXEL_UNPACK_BUFFER,0); upload_driver_ns+=plat_ns()-upload_stage;
        lin_rel(lin,bps); if(!direct) upload_release(&upload_source,src); off+= t->bl? lsz : (u64)t->pitch*th; continue; }
      /* ld is 1 unless this is a 3D texture: every slice is decoded and uploaded, not only the first (the rest used to come from past the end of the buffer, so the fog noise of the Ice Belt lake was garbage) */
      if((f->astc||f->dec) && !(dec=upload_buffer(&upload_decoded,(u64)lw*lh*ld*4+64))){ upload_release(&upload_linear,lin); if(!direct) upload_release(&upload_source,src); off+= t->bl? lsz : (u64)t->pitch*th; continue; }
      if((f->astc && t->target==GL_TEXTURE_2D && layers==1 && l+1<t->levels && a_async==(int)l && (u64)lw*lh>128u*128u && aj_on()) || (int)l<a_arr){
        aj_push(t,l,layer,lw,lh,f->bw,f->bh,lin,(size_t)rowb*th); if(!a_arr) a_async++;
        upload_release(&upload_decoded,dec); upload_release(&upload_linear,lin); if(!direct) upload_release(&upload_source,src); off+= t->bl? lsz : (u64)t->pitch*th; continue; }
      if(f->astc){ for(u32 z=0;z<ld;z++) astc_decode_par(lin+(u64)z*rowb*th,lw,lh,f->bw,f->bh,dec+(u64)z*lw*lh*4); up=dec; }
      if(tex_atmo(t) && dec){ static int fml, fmd; u64 sr=0,sg=0,sb=0,sa=0, n=(u64)lw*lh*ld;   /* build 9: what the family's decoded pixels actually look like, per level; build 13: && dec - the flag now covers driver-path BPTC textures too, and dec only exists for CPU-decoded ones: build 12 ran this block with dec=NULL on the first multi-level BPTC upload (the atmosphere cube) and crashed the session (signal 11 at tex_upload_+0x1240) */
        for(u64 k=0;k<n;k++){ sr+=dec[k*4]; sg+=dec[k*4+1]; sb+=dec[k*4+2]; sa+=dec[k*4+3]; }
        if(fml<80){ fml++; LOG("gpu: atmo-family decode %ux%u L%u of %u at %llx %s: mean rgb %.1f %.1f %.1f a %.1f\n", lw,lh,l,t->levels,(unsigned long long)t->gva,t->target==GL_TEXTURE_CUBE_MAP? "cube":"2d", n? (double)sr/n:0.0, n? (double)sg/n:0.0, n? (double)sb/n:0.0, n? (double)sa/n:0.0); }
        if(t->target==GL_TEXTURE_CUBE_MAP && l==0 && layer==0){ int bi=g_blackcube_find(t->gva);   /* build 31: sky-cube black tracking */
          if(sr==0 && sg==0 && sb==0){ if(bi<0 && g_nblackcube<16){ g_blackcube[g_nblackcube].gva=t->gva; g_blackcube[g_nblackcube].said=0; bi=g_nblackcube++; }
            if(bi>=0 && !g_blackcube[bi].said){ g_blackcube[bi].said=1; LOG("gpu: SKY-CUBE-BLACK at %llx: %ux%u x%u levels decoded all-black (rgb 0,0,0) at upload; a session on 2026-12-26 bound such a cube as the sky while black and real data arrived only with a re-create; if this address is filled or re-created later, SKY-CUBE-REFILLED/FILLED will name it\n",(unsigned long long)t->gva,t->w,t->h,t->levels); } }
          else if(bi>=0 && g_blackcube[bi].said==1){ g_blackcube[bi].said=2; LOG("gpu: SKY-CUBE-REFILLED at %llx: previously uploaded all-black, this upload decodes to mean rgb %.1f %.1f %.1f = the game filled the LIVE texture and a refresh caught it\n",(unsigned long long)t->gva,n? (double)sr/n:0.0,n? (double)sg/n:0.0,n? (double)sb/n:0.0); } }
        if(t->target==GL_TEXTURE_CUBE_MAP && l==0){ static int fc; if(fc<36){ fc++; LOG("gpu: atmo cube face %d L0 %ux%u at %llx: mean rgb %.1f %.1f %.1f a %.1f\n",layer,lw,lh,(unsigned long long)t->gva,n? (double)sr/n:0.0,n? (double)sg/n:0.0,n? (double)sb/n:0.0,n? (double)sa/n:0.0); } }   /* build 32: per-face means test the cube face-stride hypothesis (the F8 shot showed hard seams = adjacent faces disagreeing) */
        if((l==0 || l==t->levels-1) && fmd<48){ fmd++; char pth[96]; snprintf(pth,sizeof pth,"texfam_%llx_r%u_l%u.ppm",(unsigned long long)t->gva,t->dyn_refreshes,l);   /* build 11: the refresh generation is in the name, so pre- and post-refresh pixels of a family texture coexist and can be diffed: post-refresh still magenta = decode/layout branch, post-refresh sane but veil on screen = shader/CB branch */
          FILE* fo=fopen(pth,"wb"); if(fo){ fprintf(fo,"P6\n%u %u\n255\n",lw,lh); for(u64 k=0;k<n;k++) fwrite(dec+k*4,1,3,fo); fclose(fo); } } }
      else if(f->dec){ for(u32 z=0;z<ld;z++){ u32* o=(u32*)dec+(u64)z*lw*lh; const u8* sl=lin+(u64)z*rowb*th;
        if(f->dec<10){ swr_bc_decode(f->dec,sl,lw,lh,o); }
        else { const u16* q=(const u16*)sl; for(u32 y=0;y<lh;y++) for(u32 x=0;x<lw;x++){ u32 v=q[(size_t)y*(rowb/2)+x], rr,gg,bb,aa;
            if(f->dec==10){ rr=(v&15)*17; gg=((v>>4)&15)*17; bb=((v>>8)&15)*17; aa=((v>>12)&15)*17; }
            else if(f->dec==11){ rr=(v&31)*255/31; gg=((v>>5)&31)*255/31; bb=((v>>10)&31)*255/31; aa=(v>>15)? 255 : 0; }
            else { rr=(v&31)*255/31; gg=((v>>5)&63)*255/63; bb=((v>>11)&31)*255/31; aa=255; }
            o[(size_t)y*lw+x]=rr|(gg<<8)|(bb<<16)|(aa<<24); } } }
        up=dec; }
      upload_decode_ns+=plat_ns()-upload_stage;
      { static int dmp=-1, nd; if(dmp<0) dmp=getenv("SWR_DUMP_TEX")!=NULL;
        if(dmp && l==0 && layer==0 && nd<20 && (f->astc || (!f->compressed && f->bpp==4))){ char pth[128]; snprintf(pth,sizeof pth,"tex_%02d_%llx_%ux%u.ppm",nd++,(unsigned long long)t->gva,lw,lh);
          FILE* fo=fopen(pth,"wb"); if(fo){ fprintf(fo,"P6\n%u %u\n255\n",lw,lh); for(u64 k=0;k<(u64)lw*lh;k++) fwrite(up+k*4,1,3,fo); fclose(fo); } } }
      upload_stage=plat_ns();
      if(bps>=0){ glBindBuffer(GL_PIXEL_UNPACK_BUFFER,g_bp[bps].b); up=NULL; }   /* offset 0 in the buffer */
      if(f->compressed && !f->astc && !f->dec){
        GLsizei isz=(GLsizei)(rowb*th);
        u32 uo= bps<0 && (t->target==GL_TEXTURE_2D || t->target==GL_TEXTURE_2D_ARRAY || t->target==GL_TEXTURE_CUBE_MAP_ARRAY)? ur2_alloc((u32)isz) : ~0u;
        if(uo!=~0u){ memcpy(g_ur2_ptr+uo,up,(size_t)isz); glBindBuffer(GL_PIXEL_UNPACK_BUFFER,g_ur2);
          if(t->target==GL_TEXTURE_2D) glq_compressed_sub_pbo(0,GL_TEXTURE_2D,l,0,0,0,lw,lh,1,f->ifmt,isz,uo);
          else glq_compressed_sub_pbo(1,t->target,l,0,0,(GLint)layer,lw,lh,1,f->ifmt,isz,uo);
          glBindBuffer(GL_PIXEL_UNPACK_BUFFER,0); }
        else if(t->target==GL_TEXTURE_2D) glCompressedTexSubImage2D(GL_TEXTURE_2D,l,0,0,lw,lh,f->ifmt,isz,up);
        else if(t->target==GL_TEXTURE_2D_ARRAY || t->target==GL_TEXTURE_CUBE_MAP_ARRAY) glCompressedTexSubImage3D(t->target,l,0,0,layer,lw,lh,1,f->ifmt,isz,up);
        else if(t->target==GL_TEXTURE_CUBE_MAP) glCompressedTexSubImage2D(GL_TEXTURE_CUBE_MAP_POSITIVE_X+layer,l,0,0,lw,lh,f->ifmt,isz,up);
        else if(t->target==GL_TEXTURE_3D){ u8* v= g_vtc && up && ld>1 && vtc_fmt(f->ifmt)? malloc((size_t)isz*ld) : NULL;   /* NVIDIA's 4x4x4 order (g_vtc) */
          if(v) vtc_order(up,v,tw,th,ld,f->bpp);
          glCompressedTexSubImage3D(GL_TEXTURE_3D,l,0,0,0,lw,lh,ld,f->ifmt,isz*ld,v? v : up); free(v); }
      } else {
        GLenum fm= (f->astc||f->dec)? GL_RGBA : f->fmt, ty= (f->astc||f->dec)? GL_UNSIGNED_BYTE : f->type;
        if(t->target==GL_TEXTURE_2D) glTexSubImage2D(GL_TEXTURE_2D,l,0,0,lw,lh,fm,ty,up);
        else if(t->target==GL_TEXTURE_2D_ARRAY || t->target==GL_TEXTURE_CUBE_MAP_ARRAY) glTexSubImage3D(t->target,l,0,0,layer,lw,lh,1,fm,ty,up);
        else if(t->target==GL_TEXTURE_CUBE_MAP) glTexSubImage2D(GL_TEXTURE_CUBE_MAP_POSITIVE_X+layer,l,0,0,lw,lh,fm,ty,up);
        else if(t->target==GL_TEXTURE_3D) glTexSubImage3D(GL_TEXTURE_3D,l,0,0,0,lw,lh,ld,fm,ty,up);
        else if(t->target==GL_TEXTURE_1D) glTexSubImage2D(GL_TEXTURE_2D,l,0,0,lw,1,fm,ty,up);
      }
      if(f->compressed && !f->astc && !f->dec && f->ifmt>=0x8E8C && f->ifmt<=0x8E8F){   /* build 12: BPTC-family diagnostic. The atmosphere cube (guest format 0x11, ifmt 0x8E8F) is the texture the veil's effect binds, and its family was declared 4x4 blocks while BPTC blocks are 8x4: every level was sized, copied and uploaded at double the bytes and the wrong row stride. This answers, on the same bytes: did the driver accept the compressed upload (GL error), what does the driver's decode look like (GPU readback = the pixels the shader samples), what does a correct BC6H/BC7 CPU decode look like, and what does an ASTC 4x4 CPU decode look like (the rival hypothesis for 16-byte 4x4 blocks). Files land in the game folder; cap 4 textures, level 0, face 0. SWR_BPTC_GEO4=1 restores the old geometry */
        static int bdiag_said; u32 berr=glGetError();
        if(bdiag_said<12){ bdiag_said++; LOG("gpu: bptc-diag %ux%u levels=%u at %llx layer %u L%u ifmt %x: driver compressed upload %s (err 0x%x)\n",t->w,t->h,t->levels,(unsigned long long)t->gva,layer,l,f->ifmt,berr? "REPORTED AN ERROR":"accepted",(unsigned)berr); }
        static int bdiag_n, bdiag_off=-1, bdiag_pix=-1, bskip_said; if(bdiag_off<0){ bdiag_off=getenv("SWR_BPTC_DIAG")!=NULL; bdiag_pix=getenv("SWR_BPTC_PIXDIAG")!=NULL; }   /* build 15.1: kill switch. 2026-12-17: the pixel stage is now OPT-IN (SWR_BPTC_PIXDIAG=1): it cost two full CPU decodes + gmem reads + a GPU readback inline in the upload path on the first four BPTC textures of every session, and it has proven the geometry correct (Dec 17 logs: cpu-as-BC7 mean == gpu readback to the decimal, 5bb2fb000/64aa00000/64b960000) */
        if(layer==0 && l==0 && bdiag_n<4 && lw>1){
          /* build 15.1: the Dec 11 11:57 scripted run died with glibc 'corrupted size vs. prev_size' right in this
             stage, on 620x620 - the first NON-multiple-of-8 and first non-power-of-two width the pixel stage ever
             saw (the cube's 128 and the LUT's 256 proved safe across builds 12-14). Suspects: an edge write past
             the exactly-sized decode buffers on an odd/partial block row. So: skip the pixel stage for dims that
             are not clean multiples (lw%8, lh%4), pad every buffer 64 KB so any edge write lands in padding, and
             query the GL error right after the readback so an incomplete texture's zeros are never read as content. */
          if(!bdiag_pix || bdiag_off || (lw%8) || (lh%4)){ if(bdiag_pix && bskip_said<8){ bskip_said++; LOG("gpu: bptc-diag pixel stage skipped at %llx %ux%u (off=%d lw%%8=%u lh%%4=%u): heap-corruption guard, see the build 15.1 comment\n",(unsigned long long)t->gva,t->w,t->h,bdiag_off,(unsigned)(lw%8),(unsigned)(lh%4)); } }
          else { bdiag_n++;
          u32 kind= (f->ifmt==0x8E8C || f->ifmt==0x8E8D)? 7 : 8;   /* BC7 family / BC6H family */
          u32 lsz0=(u32)(rowb*th); double cr=0,cg=0,cbl=0,ar=0,ag=0,ab=0,gr=0,gg=0,gb=0; u64 cn=0,an=0,gn=0, neg=0, bad=0; float mn=1e30f, mx=-1e30f;
          u32* oc=(u32*)calloc((size_t)lw*lh+16384,4); u8* oa=(u8*)calloc((size_t)lw*lh*4+65536,1); float* og=(float*)calloc((size_t)lw*lh*4+16384,4); u8* g2=NULL; FILE* fo; char pth[128];   /* build 15.1: 64 KB of padding past the exact size on every buffer; the loops index k<lw*lh so the padding is never read */
          if(oc && swr_bc_decode(kind,lin,lw,lh,oc)){ for(u32 k=0;k<lw*lh;k++){ cr+=(oc[k]&0xFF); cg+=(oc[k]>>8)&0xFF; cbl+=(oc[k]>>16)&0xFF; } cn=lw*lh;
            snprintf(pth,sizeof pth,"bptcdiag_%llx_l0_bptc.ppm",(unsigned long long)t->gva); fo=fopen(pth,"wb");
            if(fo){ fprintf(fo,"P6\n%u %u\n255\n",lw,lh); for(u32 k=0;k<lw*lh;k++){ u8 px[3]; px[0]=oc[k]&0xFF; px[1]=(oc[k]>>8)&0xFF; px[2]=(oc[k]>>16)&0xFF; fwrite(px,1,3,fo); } fclose(fo); } }
          g2=(u8*)malloc((size_t)lsz0*2); if(g2 && oa){ gmem_read(t->gva+off,g2,(size_t)lsz0*2); astc_decode_image(g2,lw,lh,4,4,oa);
            for(u32 k=0;k<lw*lh;k++){ ar+=oa[k*4]; ag+=oa[k*4+1]; ab+=oa[k*4+2]; } an=lw*lh;
            snprintf(pth,sizeof pth,"bptcdiag_%llx_l0_astc.ppm",(unsigned long long)t->gva); fo=fopen(pth,"wb");
            if(fo){ fprintf(fo,"P6\n%u %u\n255\n",lw,lh); fwrite(oa,3,(size_t)lw*lh,fo); fclose(fo); } }
          { GLenum rtf= t->target==GL_TEXTURE_CUBE_MAP? (GLenum)GL_TEXTURE_CUBE_MAP_POSITIVE_X : t->target;   /* no rebind: image functions take the face/target enum and act on the texture the upload loop already bound */
            if(og){ glGetTexImage(rtf,0,GL_RGBA,GL_FLOAT,og); { u32 rerr=glGetError(); if(rerr) LOG("gpu: bptc-diag readback %ux%u at %llx: glGetTexImage err 0x%x - the texture is incomplete or the format combo is invalid, so the gpu.ppm below is calloc zeros, NOT what the GPU holds\n",lw,lh,(unsigned long long)t->gva,(unsigned)rerr); } mb_reset();
              int hdr= f->ifmt==0x8E8E || f->ifmt==0x8E8F;
              snprintf(pth,sizeof pth,"bptcdiag_%llx_l0_gpu.ppm",(unsigned long long)t->gva); fo=fopen(pth,"wb");
              if(fo){ fprintf(fo,"P6\n%u %u\n255\n",lw,lh);
                for(u32 y=0;y<lh;y++) for(u32 x=0;x<lw;x++){ u8 px[3];
                  for(int c=0;c<3;c++){ float v=og[((size_t)y*lw+x)*4+c];
                    if(v!=v || v>1e30f || v<-1e30f){ bad++; v=0; }
                    else { if(v<mn) mn=v; if(v>mx) mx=v; }
                    if(hdr) v=v/(1.f+v); if(v<0){ neg++; v=0; } if(v>1) v=1;
                    px[c]=(u8)(v*255.f+0.5f); if(c==0) gr+=v; else if(c==1) gg+=v; else gb+=v; }
                  fwrite(px,1,3,fo); }
                fclose(fo); }
              gn=(u64)lw*lh; } }
          LOG("gpu: bptc-diag %ux%u at %llx L0 ifmt %x: cpu-as-BC%d mean %.1f %.1f %.1f (%llu px) | cpu-as-ASTC4x4 mean %.1f %.1f %.1f | gpu readback mean %.3f %.3f %.3f min %.4g max %.4g, %llu negative, %llu invalid -> bptcdiag_%llx_l0_bptc/astc/gpu.ppm\n",
              t->w,t->h,(unsigned long long)t->gva,f->ifmt,kind==7? 7 : 6, cn? cr/cn : 0,cn? cg/cn : 0,cn? cbl/cn : 0,(unsigned long long)cn,
              an? ar/an : 0,an? ag/an : 0,an? ab/an : 0, gn? gr/gn : 0,gn? gg/gn : 0,gn? gb/gn : 0,(double)mn,(double)mx,(unsigned long long)neg,(unsigned long long)bad,(unsigned long long)t->gva);
          free(oc); free(oa); free(og); free(g2); } }
      }
      if(bps>=0){ glBindBuffer(GL_PIXEL_UNPACK_BUFFER,0); bp_done(bps); }
      upload_driver_ns+=plat_ns()-upload_stage;
      upload_release(&upload_decoded,dec); lin_rel(lin,bps); if(!direct) upload_release(&upload_source,src);
      off+= t->bl? lsz : (u64)t->pitch*th;
    }
  }
  if(a_arr) a_async=a_arr;
  t->abase=a_async; if((t->target==GL_TEXTURE_2D || a_arr) && f->astc && t->levels>1) glTexParameteri(t->target,GL_TEXTURE_BASE_LEVEL,a_async);   /* async levels come later (aj_drain) */
  u64 upload_total=plat_ns()-upload_start;
  tex_stage_totals[0]+=upload_total; tex_stage_totals[1]+=upload_read_ns; tex_stage_totals[2]+=upload_unpack_ns; tex_stage_totals[3]+=upload_decode_ns; tex_stage_totals[4]+=upload_driver_ns;
  if(upload_total>10000000ull) LOG("texture upload: %ux%ux%u levels=%u format=%x astc=%u decode=%u bytes=%llu total=%.2f read=%.2f unpack=%.2f decode=%.2f driver=%.2f ms\n",t->w,t->h,t->d,t->levels,t->fkey,f->astc,f->dec,(unsigned long long)t->size,upload_total/1e6,upload_read_ns/1e6,upload_unpack_ns/1e6,upload_decode_ns/1e6,upload_driver_ns/1e6);

}
static u32 g_tex_bud_frame; static i64 g_tex_bud; static u64 st_tex_chk;
static u32 g_dyn_bud_frame; static i64 g_dyn_bud;   /* dynamic-content refresh: own budget, so one streamed volume cannot starve it */
static u32 g_prov_bud_frame; static i64 g_prov_bud;   /* build 21: provisional-texture settling gets its own budget too, so a load burst cannot starve it and it cannot starve the generic path */

static u64 fast_hash(const u8* p, u64 size, int sampled){
  const u64* q=(const u64*)p; u64 n=size/8, step= (sampled && n>8192)? 16 : 1;   /* sample one word per 128 bytes */
  u64 a=0x9E3779B97F4A7C15ull, b=0xC2B2AE3D27D4EB4Full, c=0x165667B19E3779F9ull, d=0x27D4EB2F165667C5ull; u64 i=0;
  for(; i+3*step<n; i+=4*step){ a=(a^q[i])*0x100000001B3ull; b=(b^q[i+step])*0x100000001B3ull; c=(c^q[i+2*step])*0x100000001B3ull; d=(d^q[i+3*step])*0x100000001B3ull; }
  for(; i<n; i+=step){ a=(a^q[i])*0x100000001B3ull; }
  for(u64 k=n*8;k<size;k++){ b=(b^p[k])*0x100000001B3ull; }
  return a ^ (b<<1) ^ (c<<2) ^ (d<<3) ^ size; }
static u64 sample_hash(u64 gva, u64 len); static int g_nosample;

/* Copy-engine writes: Prime 4 streams a texture's large mips in with DMA after it is already in use with only the
   small ones; the polled change check backs off to every 20 frames under a 24 MB/frame budget, so at a level load
   hundreds of textures waited and showed the unloaded levels (zero ASTC blocks decode magenta: the cannon and the
   ground were magenta for about 2 s after loading). A texture a DMA wrote into is checked the next time it is used */
/* the last 1024 copy-engine writes as ranges: a texture is checked when one of them overlapped it since its last
   check. (A 4 KB block map treated anything over 256 MB as always written: Prime 4's 363 MB lighting volume was
   hashed every frame, 1.8 ms instead of 0.05 for all change checks.) After more writes than the log holds, textures
   up to 16 MB are checked; bigger ones are left to the polled check */
#define DMR 1024
static struct { u64 a, e; } g_dmr[DMR]; static u32 g_dma_gen;
void gpu_gl_dma_written(u64 a, u64 n){ if(!n) return; g_dma_gen++; u32 k=g_dma_gen&(DMR-1); g_dmr[k].a=a; g_dmr[k].e=a+n; }
static int tex_dma_dirty(u32* seen, u64 gva, u64 size){
  if(*seen==g_dma_gen) return 0; u32 s=*seen, n=g_dma_gen-s; *seen=g_dma_gen; if(!size) return 0;
  if(n>=DMR) return size<=(16u<<20);
  for(u32 g=s+1; g!=g_dma_gen+1; g++){ u32 k=g&(DMR-1); if(g_dmr[k].a<gva+size && gva<g_dmr[k].e) return 1; }
  return 0; }
static u64 mem_hash(u64 gva, u64 size){
  /* quick sample: one word per 64 bytes + the first 4K */
  u64 h=1469598103934665603ull; u8* p=gmem_ptr(gva,size);
  if(p) return fast_hash(p,size,1);
  for(u64 o=0;o<size;o+=4096){ u64 v[8]; gmem_read(gva+o,v,size-o<64? size-o : 64); for(int i=0;i<8;i++){ h^=v[i]; h*=1099511628211ull; } }
  return h; }

static u64 rt_sig(u64 gva){ u8* p=gmem_ptr(gva,4096); if(p) return fast_hash(p,4096,0); u8 b[4096]; gmem_read(gva,b,4096); return fast_hash(b,4096,0); }

static GLenum tex_target(u32 type, u32 depth){
  switch(type){ case 0: return GL_TEXTURE_2D; case 1: case 7: return depth>1? GL_TEXTURE_2D_ARRAY : GL_TEXTURE_2D; case 2: return GL_TEXTURE_3D; case 3: return GL_TEXTURE_CUBE_MAP;
    case 4: case 5: return GL_TEXTURE_2D_ARRAY; case 8: return GL_TEXTURE_CUBE_MAP_ARRAY; default: return GL_TEXTURE_2D; } }
/* generation counter for the TIC -> texture mapping. Bump it on anything that can change what a TIC
   resolves to (tex created/freed, RT dropped or recreated, FBO attachments, clears, new frame).
   tex_from_tic memoizes its result while this stays the same */
static u32 g_tmap_gen=1;

static u64 tex_creation_ns,tex_creation_names_ns,tex_creation_storage_ns,tex_creation_calls;
static Tex* tex_create(u64 gva, u32 w, u32 h, u32 d, u32 levels, GLenum target, GlFmt f, u32 fkey, u32 bl, u32 bh, u32 bd, u32 pitch, int is_rt){
  u64 creation_start=plat_ns(),creation_stage; tex_creation_calls++;
  g_tmap_gen++;
  /* build 8 (veil hunt): the atmosphere/grade family (small multi-level ASTC: 4x4, 64x64, 128-cube, uploaded
     once at area load and never written by any GPU op, DMA or CPU write again in the port) skips the driver's
     compressed upload and decodes with the runtime's own decoder instead. The compressed path (tex_format's hw-ASTC
     rewrite) hands the guest's raw blocks to the driver to decode at sample time; that is the prime suspect for
     the scan/save white veil, a pure artifact per the console check. These textures are tiny, so the CPU cost at
     area load is nothing. SWR_ASTC_HW_ATMO=1: keep the driver path */
  { static int atmo_hw=-1; if(atmo_hw<0) atmo_hw=getenv("SWR_ASTC_HW_ATMO")!=NULL;
    if(!atmo_hw && !f.astc && f.compressed && !f.dec && f.ifmt>=0x93B0 && f.ifmt<=0x93DD &&
       (target==GL_TEXTURE_2D || target==GL_TEXTURE_CUBE_MAP) && levels>1 && w<=128 && h<=128){
      f.astc=1; f.ifmt= f.ifmt>=0x93D0 ? (GLenum)GL_SRGB8_ALPHA8 : (GLenum)GL_RGBA8;
      static int msaid; if(msaid<12){ msaid++; LOG("gpu: small multi-level ASTC %ux%u levels=%u at %llx: decoded by the runtime, not the driver's compressed upload (SWR_ASTC_HW_ATMO=1 keeps the driver path)\n", w,h,levels,(unsigned long long)gva); } } }
  /* build 14 (veil hunt): the BPTC family (guest 0x17/0x10/0x11 -> driver ifmt 0x8E8C-0x8E8F: BC7/BPTC-UNORM,
     BPTC signed/unsigned float) is decoded by the runtime's own BCn decoder and uploaded as RGBA8, because the
     NVIDIA driver REJECTS the compressed uploads (err 0x501 GL_INVALID_VALUE on levels 0-4; the texture stays
     incomplete and samples black) even with build 12's correct 8x4 block geometry. The CPU decoder
     (swr_bc_decode kind 7=BC7, 8=BC6H) reads the same bytes and produces correct pixels (proven by the
     bptc-diag: the cube's L0 decodes to a plausible mean 121/121/104, the 256x256 into 3331 structured
     colors). This rides the existing f->dec machinery exactly like the GLES non-native-BC fallback. The
     8-bit RGBA8 clamp on BC6H HDR output is a known trade (values >1.0 clip); if the sky reads too dim or
     flat, the next step is GL_RGBA16F float storage + a float upload. SWR_BPTC_HW=1 keeps the driver path. */
  /* build 15: build 14's rewrite was scoped too wide and broke the whole scene. The Dec 11 11:21 session log
     shows it caught the 640x320x736 volumetric-fog volume (guest 0x11, 75 MB compressed): 5.4 SECONDS of
     single-threaded BC6H decode on the GPU thread inside one texture upload, 602 MB of decoded RGBA8 in VRAM,
     and the fog's HDR float data clamped to 8-bit - volumetric fog touches every pixel of an area, so that
     alone makes all rendering look broken. It also caught 620x620x4 (guest 0x10 -> 0x8E8E BC6H SIGNED float),
     which decode_bc6 decodes as UNSIGNED (the public API has no signed pass-through) = a garbage LUT volume.
     The scope is now 2D and CUBE_MAP only, and only the proven ifmts (0x8E8C/8D BC7, 0x8E8F BC6H-unsigned):
     the 2D/cube BPTC textures the driver rejects (err 0x501) and the CPU decode is proven on (the atmosphere
     cube, the 256x256 LUT). 3D textures, arrays and signed float ride the driver path exactly as before.
     SUPERSEDED by build 16 below: even this scoped rewrite corrupted the arm/visor textures (A/B vs the driver
     path, Dec 12), so the rewrite is opt-in now. */
  /* build 16 (veil hunt): the CPU decode is now OPT-IN (SWR_BPTC_CPU=1); the driver's compressed path is the default.
     The A/B that settled it, Dec 12, same scripted replay (veil_test.csv, the recorded Dec 11 trace) on nvidia:
     run A = build 15.1 default (CPU decode of 2D/cube 0x8E8C-F), run B = SWR_BPTC_HW=1 (driver path). B renders
     clean: the arm/visor textures in the scan view show real pixels; A shows rainbow static on exactly those
     textures. The bptc-diag means ("plausible") never caught it: the CPU decode's damage is block-level,
     top rows sane and the rest noise (see the archived bptcdiag_*_bptc.ppm: 5bb2fb000 is white over the top
     quarter and static below, 5c758e200 the same split) - the decode walks past the level's real data. And the
     0x501 the whole rewrite was justified by reproduces identically on the driver path (run B's diag) WITHOUT
     corrupting what renders: on this driver it is cosmetic, not fatal. So builds 14-15 chased a red herring and
     the rewrite itself was the corruption RiRi photographed at 11:21 on Dec 11. The geometry fix (build 12),
     the diag and the atmo refresh all stay; only the decode default flips. SWR_BPTC_CPU=1 re-arms the rewrite
     for whoever wants it. */
  { static int bptc_cpu=-1; if(bptc_cpu<0) bptc_cpu=getenv("SWR_BPTC_CPU")!=NULL;
    if(bptc_cpu && f.compressed && !f.astc && !f.dec && (f.ifmt==0x8E8C || f.ifmt==0x8E8D || f.ifmt==0x8E8F)
       && (target==GL_TEXTURE_2D || target==GL_TEXTURE_CUBE_MAP)){
      f.dec= (u8)((f.ifmt==0x8E8C || f.ifmt==0x8E8D)? 7 : 8);   /* BC7 / BC6H unsigned; 0x8E8E signed float is out of scope: decode_bc6 has no signed pass-through */
      f.ifmt= f.ifmt==0x8E8D ? (GLenum)GL_SRGB8_ALPHA8 : (GLenum)GL_RGBA8;
      f.fmt=GL_RGBA; f.type=GL_UNSIGNED_BYTE;
      static int bsaid; if(bsaid<12){ bsaid++; LOG("gpu: BPTC-family %ux%u levels=%u at %llx: decoded by the runtime's BCn decoder (kind %d), not the driver's compressed upload (SWR_BPTC_CPU=1 opt-in; build 17: with the 4x4 geometry reverted the driver path is expected to accept these again - if it still logs 0x501 for them, the build 12 geometry was not the whole story)\n", w,h,levels,(unsigned long long)gva,f.dec); } } }
  Tex* t=calloc(1,sizeof *t); t->swz[0]=GL_RED; t->swz[1]=GL_GREEN; t->swz[2]=GL_BLUE; t->swz[3]=GL_ALPHA; t->gva=gva; t->w=w; t->h=h; t->d=d; t->levels=levels; t->target=target; t->f=f; t->fkey=fkey; t->bl=bl; t->bh=bh; t->bd=bd; t->pitch=pitch; t->is_rt=is_rt;
  t->atmo= (f.astc || (f.compressed && ((f.ifmt>=0x93B0 && f.ifmt<=0x93DD) || (f.ifmt>=0x8E8C && f.ifmt<=0x8E8F)))) && (target==GL_TEXTURE_2D || target==GL_TEXTURE_CUBE_MAP) && levels>1 && w<=128 && h<=128;   /* build 10: the atmosphere/grade family, flagged for every decode mode; build 12: the BPTC family joins, so the atmosphere cube itself gets the 4-frame refresh gate and ATMO-FAMILY tagging */
  t->prov= (f.astc || f.compressed) && !is_rt && !t->atmo && (target==GL_TEXTURE_2D || target==GL_TEXTURE_CUBE_MAP);   /* build 21: provisional - the guest CPU fills compressed textures after the port uploads them and nothing marks the write, so these are re-checked on their own budget until their bytes settle (see the provisional refresh block) */
  creation_stage=plat_ns();
  glGenTextures(1,&t->id); glBindTexture(target,t->id);
  tex_creation_names_ns+=plat_ns()-creation_stage; creation_stage=plat_ns();
  GLenum ifmt=f.ifmt; u32 sw=is_rt? SC(w) : w, sh=is_rt? SC(h) : h;
  if(target==GL_TEXTURE_2D || target==GL_TEXTURE_CUBE_MAP) glTexStorage2D(target,levels,ifmt,sw,sh);
  else if(target==GL_TEXTURE_CUBE_MAP_ARRAY) glTexStorage3D(target,levels,ifmt,sw,sh,d*6>6? d : 6);
  else glTexStorage3D(target,levels,ifmt,sw,sh,d);
  if(ifmt>=0x8E8C && ifmt<=0x8E8F){ u32 serr=glGetError(); if(serr){ static int ssaid; if(ssaid<8){ ssaid++; LOG("gpu: BPTC storage %ux%u levels=%u ifmt %x at %llx: glTexStorage reported err 0x%x (cleared here so later stages attribute their own errors; if this fires the texture is incomplete and every compressed upload to it fails, which is the 0x501 the diag kept showing)\n",w,h,levels,ifmt,(unsigned long long)gva,(unsigned)serr); } } }
  tex_creation_storage_ns+=plat_ns()-creation_stage;
  glTexParameteri(target,GL_TEXTURE_MAX_LEVEL,(GLint)levels-1);
  t->last_used=g_frame; u32 k=hkey(gva); t->next=texh[k]; texh[k]=t;
  tex_creation_ns+=plat_ns()-creation_start;
  return t; }

/* with dynamic resolution several RTs share an address (Prime 4's depth: 1600x900 and 1440x808 in one frame);
   the one drawn to last holds what the game reads */
static u64 g_wtick;
static Tex* tex_find_rt(u64 gva){ Tex* b=NULL; for(Tex* t=texh[hkey(gva)];t;t=t->next) if(t->gva==gva && t->is_rt && (!b || t->wtick>b->wtick)) b=t; return b; }

/* the game samples an RT through a smaller TIC (DRS, crops). On hw uv 1.0 is the TIC edge, not the RT
   edge, so hand out a copy of just that region */
static PFNGLCOPYIMAGESUBDATAPROC p_cis; static u64 st_rt_crop;

static Tex* rt_crop(Tex* rt, u32 w, u32 h){
  static int nocrop=-1; if(nocrop<0) nocrop=getenv("SWR_NO_RTCROP")!=NULL;
  if(!p_cis || nocrop) return rt;
  Tex* c=rt->crop;
  if(c && (c->w!=w || c->h!=h)){ glDeleteTextures(1,&c->id); if(c->view) glDeleteTextures(1,&c->view); free(c); c=rt->crop=NULL; }
  if(!c){ g_tmap_gen++; c=calloc(1,sizeof *c); c->gva=rt->gva; c->w=w; c->h=h; c->d=1; c->levels=1; c->target=GL_TEXTURE_2D; c->f=rt->f; c->fkey=rt->fkey; c->is_rt=1; c->bl=rt->bl; c->bh=rt->bh;
    c->swz[0]=GL_RED; c->swz[1]=GL_GREEN; c->swz[2]=GL_BLUE; c->swz[3]=GL_ALPHA;
    glGenTextures(1,&c->id); glBindTexture(GL_TEXTURE_2D,c->id); glTexStorage2D(GL_TEXTURE_2D,1,rt->f.ifmt,SC(w),SC(h));
    glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MAX_LEVEL,0); c->crop_gen=~0u; rt->crop=c;
    static int said; if(said<10){ said++; LOG("gpu: %ux%u texture reads the %ux%u render target (%llx): only that region is used\n",w,h,rt->w,rt->h,(unsigned long long)rt->gva); } }
  if(c->crop_gen!=rt->wgen){ p_cis(rt->id,GL_TEXTURE_2D,0,0,0,0,c->id,GL_TEXTURE_2D,0,0,0,0,(GLsizei)SC(w),(GLsizei)SC(h),1); c->crop_gen=rt->wgen; st_rt_crop++; }
  c->last_used=g_frame; return c; }
/* copies into mip levels of textures we assemble from RTs. Drivers disagree here (RX 7600: levels > 0
   come back black with CopyImageSubData, NVIDIA is fine), so gl_selftest() decides at startup:
   0 = glCopyImageSubData, 1 = blit. g_mipgen_manual: glGenerateMipmap from base level > 0 is broken,
   build the levels with linear blits */
static GLuint g_rfbo, g_dfbo; static GLuint g_fbo, g_scratch_vao;
static int g_lvl_mode, g_mipgen_manual;

static void lvl_attach(GLenum fbt, GLuint tex, GLenum target, int level, int layer){
  if(target==GL_TEXTURE_2D || !tex) glFramebufferTexture2D(fbt,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,tex,level);
  else if(target==GL_TEXTURE_CUBE_MAP) glFramebufferTexture2D(fbt,GL_COLOR_ATTACHMENT0,GL_TEXTURE_CUBE_MAP_POSITIVE_X+(GLenum)layer,tex,level);
  else glFramebufferTextureLayer(fbt,GL_COLOR_ATTACHMENT0,tex,level,layer); }

/* color blit src(target/level/layer) -> dst(level/layer); saves and restores scissor, srgb, color mask */
static void lvl_blit(GLuint src, GLenum st, int sl, int slay, GLsizei sw, GLsizei sh, GLuint dst, GLenum dtg, int dl, int dlay, GLsizei dw, GLsizei dh, GLenum filt){
  /* glGetIntegerv, not glGetBooleanv: only the former goes through the GL call queue */
  GLboolean sc=glIsEnabled(GL_SCISSOR_TEST), sr=glIsEnabled(GL_FRAMEBUFFER_SRGB); GLint cm[4]={1,1,1,1}; glGetIntegerv(GL_COLOR_WRITEMASK,cm);
  glDisable(GL_SCISSOR_TEST); glDisable(GL_FRAMEBUFFER_SRGB); glColorMaski(0,1,1,1,1);
  glBindFramebuffer(GL_READ_FRAMEBUFFER,g_rfbo); lvl_attach(GL_READ_FRAMEBUFFER,src,st,sl,slay); glReadBuffer(GL_COLOR_ATTACHMENT0);
  glBindFramebuffer(GL_DRAW_FRAMEBUFFER,g_dfbo); lvl_attach(GL_DRAW_FRAMEBUFFER,dst,dtg,dl,dlay); { GLenum b=GL_COLOR_ATTACHMENT0; glDrawBuffers(1,&b); }
  glBlitFramebuffer(0,0,sw,sh,0,0,dw,dh,GL_COLOR_BUFFER_BIT,filt);
  glFramebufferTexture2D(GL_DRAW_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,0,0); glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,0,0);
  glBindFramebuffer(GL_FRAMEBUFFER,g_fbo); if(sc) glEnable(GL_SCISSOR_TEST); if(sr) glEnable(GL_FRAMEBUFFER_SRGB); glColorMaski(0,cm[0]!=0,cm[1]!=0,cm[2]!=0,cm[3]!=0); }

/* read one texel of a level via the read fbo (glReadPixels is queued, glGetTextureSubImage isn't) */
static void lvl_read1(GLuint tex, GLenum target, int level, int layer, GLint x, GLint y, float* out){
  glBindFramebuffer(GL_READ_FRAMEBUFFER,g_rfbo); lvl_attach(GL_READ_FRAMEBUFFER,tex,target,level,layer); glReadBuffer(GL_COLOR_ATTACHMENT0);
  glReadPixels(x,y,1,1,GL_RGBA,GL_FLOAT,out);
  glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,0,0); glBindFramebuffer(GL_FRAMEBUFFER,g_fbo); }

static void lvl_copy(GLuint src, GLuint dst, GLenum target, int level, int layer, GLsizei w, GLsizei h, int color){
  if(!g_lvl_mode || !color){ p_cis(src,GL_TEXTURE_2D,0,0,0,0,dst,target,level,0,0,target==GL_TEXTURE_2D? 0 : layer,w,h,1); return; }
  lvl_blit(src,GL_TEXTURE_2D,0,0,w,h,dst,target,level,layer,w,h,GL_NEAREST); }

/* fill levels from+1..levels-1 from level 'from' */
static void lvl_gen(GLuint tex, GLenum target, int from, int levels, u32 layers, u32 W0, u32 H0){
  if(!g_mipgen_manual){
    glBindTexture(target,tex); glTexParameteri(target,GL_TEXTURE_BASE_LEVEL,from); glTexParameteri(target,GL_TEXTURE_MAX_LEVEL,levels-1);
    glGenerateMipmap(target); glTexParameteri(target,GL_TEXTURE_BASE_LEVEL,0); return; }
  u32 nl= target==GL_TEXTURE_CUBE_MAP? 6 : target==GL_TEXTURE_2D? 1 : layers;
  for(int l=from;l+1<levels;l++){ GLsizei sw=(GLsizei)(W0>>l), sh=(GLsizei)(H0>>l), dw=(GLsizei)(W0>>(l+1)), dh=(GLsizei)(H0>>(l+1));
    if(sw<1) sw=1; if(sh<1) sh=1; if(dw<1) dw=1; if(dh<1) dh=1;
    for(u32 y=0;y<nl;y++) lvl_blit(tex,target,l,(int)y,sw,sh,tex,target,l+1,(int)y,dw,dh,GL_LINEAR); }
  glBindTexture(target,tex); glTexParameteri(target,GL_TEXTURE_MAX_LEVEL,levels-1); }
/* cubemaps / arrays drawn face by face: each face+mip is its own 2D RT at
   gva + layer*layer_size + mip_offset. gather them into a real cube texture (GPU copies, only when a
   face changed) so cube samplers get something */
static u64 st_lay_copy; static int g_fb_sig_ok; static void mb_reset(void);
/* 3D texture rendered slice by slice. In 3D block linear the slices of a block interleave per GOB:
   base + (z % block_depth) * (block_height * 512) + (z / block_depth) * block_layer_size.
   gather them into a 3D texture, copying only changed slices */
static u64 st_vol_copy;

static u64 slice3d_addr(u64 gva, u32 w, u32 h, u32 d, const GlFmt* f, u32 bh, u32 bd, u32 z){
  u32 tw=(w+f->bw-1)/f->bw, th=(h+f->bh-1)/f->bh; u32 rowb=tw*f->bpp; u32 gx=(rowb+63)/64, gy=(th+7)/8;
  u32 b=bh; while(b>0 && gy<=(1u<<(b-1))) b--;
  u32 bdd=bd; while(bdd>0 && d<=(1u<<(bdd-1))) bdd--;
  u64 gys=((u64)(gy+(1u<<b)-1)>>b)<<b;
  return gva + (u64)(z>>bdd)*gx*gys*(1ull<<bdd)*512ull + ((u64)(z&((1u<<bdd)-1))<<b)*512ull; }

static Tex* vol_from_slices(Tex* rt0, u64 gva, u32 w, u32 h, u32 d, GlFmt f, u32 bh, u32 bd){
  if(!p_cis || d<2 || d>256 || !rt0->bl) return NULL;
  Tex* sl[256]; u32 sig=2166136261u;
  static int dbg=-1; if(dbg<0) dbg=getenv("SWR_LAYDBG")!=0;
  for(u32 z=0;z<d;z++){ u64 sa=slice3d_addr(gva,w,h,d,&f,bh,bd,z); Tex* r=tex_find_rt(sa);
    if(!r || r->target!=GL_TEXTURE_2D || r->w!=w || r->h!=h || r->f.ifmt!=rt0->f.ifmt){
      if(dbg){ static int n; if(n<20){ n++; LOG("voldbg %llx %ux%ux%u bh=%u bd=%u z=%u at %llx: %s\n",(unsigned long long)gva,w,h,d,bh,bd,z,(unsigned long long)sa,r? "different rt" : "no rt"); } }
      return NULL; }
    sl[z]=r; sig=(sig^(r->wgen+z*31))*16777619u; sig=(sig^(u32)(uintptr_t)r)*16777619u; }
  Tex* c=rt0->lay;
  if(c && (c->w!=w || c->h!=h || c->d!=d || c->target!=GL_TEXTURE_3D || c->fkey!=rt0->fkey || c->pitch!=SC(w))){
    glDeleteTextures(1,&c->id); if(c->view) glDeleteTextures(1,&c->view); free(c); c=rt0->lay=NULL; g_fb_sig_ok=0; g_tmap_gen++; }
  if(!c){ g_tmap_gen++; c=calloc(1,sizeof *c); c->gva=gva; c->w=w; c->h=h; c->d=d; c->levels=1; c->target=GL_TEXTURE_3D; c->f=rt0->f; c->fkey=rt0->fkey; c->is_rt=1; c->bl=1; c->bh=bh; c->pitch=SC(w);
    c->swz[0]=GL_RED; c->swz[1]=GL_GREEN; c->swz[2]=GL_BLUE; c->swz[3]=GL_ALPHA;
    glGenTextures(1,&c->id); glBindTexture(GL_TEXTURE_3D,c->id); glTexStorage3D(GL_TEXTURE_3D,1,rt0->f.ifmt,SC(w),SC(h),d);
    glTexParameteri(GL_TEXTURE_3D,GL_TEXTURE_MAX_LEVEL,0); c->crop_gen=~0u; rt0->lay=c; mb_reset();
    static int said; if(said<12){ said++; LOG("gpu: 3D texture %ux%ux%u (%llx) assembled from its %u GPU-rendered slices\n",w,h,d,(unsigned long long)gva,d); } }
  if(c->crop_gen!=sig){
    for(u32 z=0;z<d;z++) p_cis(sl[z]->id,GL_TEXTURE_2D,0,0,0,0,c->id,GL_TEXTURE_3D,0,0,0,(GLint)z,(GLsizei)SC(w),(GLsizei)SC(h),1);
    c->crop_gen=sig; st_vol_copy++; }
  c->last_used=g_frame; return c; }

static int getenv_cached_nomip(void){ static int v=-1; if(v<0) v=getenv("SWR_NO_RT_MIPS")!=NULL; return v; }
static int getenv_cached_coherence(void){ static int v=-1; if(v<0) v=getenv("SWR_TEXTURE_COHERENCE_TEST")!=NULL; return v; }
static int getenv_cached_dynrefresh(void){ static int v=-1; if(v<0) v=getenv("SWR_NO_DYN_REFRESH")!=NULL; return v; }
static int getenv_cached_prov(void){ static int v=-1; if(v<0) v=getenv("SWR_NO_PROVISIONAL")!=NULL; return v; }
/* build 25: slow full-hash re-check cadence (frames) for settled provisional textures. SWR_PROV_SLOW_S=0: build 21 graduation */
static u32 getenv_prov_slow_frames(void){ static int v=-1; if(v<0){ const char* e=getenv("SWR_PROV_SLOW_S"); int sec=e&&e[0]? atoi(e) : 5; v=sec>0? sec*60 : 0; } return (u32)v; }
static int getenv_cached_depthregs(void){ static int v=-1; if(v<0) v=getenv("SWR_DEPTH_REGS")!=NULL; return v; }

/* the render target holding face/layer y of a level: its own RT, or layer y of the level's RT drawn with all layers
   at once (its vol, current when it was the last thing written there). Metroid Prime 4 blends two reflection probes
   into a 128x128 cube map this way, all six faces per mip in one draw; the cube TIC then got the plain 2D target, a
   cube sampler read nothing and everything lit by it (the arm cannon first) went black while the blend ran */
static Tex* lay_src(u64 base, u64 lsz, u32 y, int* layer){
  Tex* b=tex_find_rt(base); *layer=-1;
  if(b && b->vol && b->vol->target==GL_TEXTURE_2D_ARRAY && y<b->vol->d && b->vol->wtick==b->wtick){ *layer=(int)y; return b; }
  return tex_find_rt(base+(u64)y*lsz); }
/* build 26: layered (RT-assembled) texture work accounting + a per-frame budget.
   RiRi's 2026-12-23 session: the GPU thread spent 3400 ms a frame in here with "GPU thread CPU busy 0%"
   (parked inside a driver call) and the guest clock sat on its 30 s cap, which is the 33.9 s cutscene freeze.
   The budget stops one frame from handing the GPU thread more copies than it can finish; the accounting splits
   a slow call into sig walk / copies / mip generation / storage / readback and names the texture.
   SWR_LAY_CAP=<copies a frame, default 96, 0 = unlimited>, SWR_LAY_MS=<ms a frame, default 250, 0 = off>,
   SWR_LAY_SLOW_MS=<log a single call slower than this, default 50, 0 = off> */
static u32 g_lay_copies, g_lay_frame, g_lay_calls, g_lay_defer, g_lay_copy_tot;
static u64 g_lay_fr_t0;
static int lay_budget_over(void){
  static int cap=-1, msv=-1;
  if(cap<0){ const char* e=getenv("SWR_LAY_CAP"); cap= e&&e[0]? atoi(e) : 96; if(cap<0) cap=0; }
  if(msv<0){ const char* e=getenv("SWR_LAY_MS"); msv= e&&e[0]? atoi(e) : 250; if(msv<0) msv=0; }
  if(cap && (int)g_lay_copies>=cap) return 1;
  if(msv && g_lay_fr_t0 && plat_ns()-g_lay_fr_t0 > (u64)msv*1000000ull) return 1;
  return 0;
}
static Tex* layered_from_rts(Tex* rt0, u64 gva, u32 w, u32 h, u32 d, u32 levels, GLenum target, GlFmt f, u32 fkey, u32 bl, u32 bh, u32 bd){
  if(!p_cis || levels>15 || d<1) return NULL;
  if(g_lay_frame!=(u32)g_frame){ g_lay_frame=(u32)g_frame; g_lay_copies=0; g_lay_fr_t0=plat_ns(); }
  u64 lay_z=plat_ns(), lay_sig_t=0, lay_cpy_t=0, lay_gen_t=0, lay_crt_t=0, lay_rd_t=0;
  int lay_over=0; u32 lay_copies0=g_lay_copies;
  g_lay_calls++;
  u64 loff[16], lsz=0; for(u32 l=0;l<levels;l++){ loff[l]=lsz; lsz+= bl? bl_level_size(w,h,1,&f,bh,bd,l,NULL) : 0; }
  if(!bl) return NULL;
  if(d>1){ u64 al=512ull<<bh; lsz=(lsz+al-1)/al*al; }
  Tex* c=rt0->lay;
  if(c && (c->w!=w || c->h!=h || c->d!=d || c->levels!=levels || c->target!=target || c->fkey!=rt0->fkey)){
    glDeleteTextures(1,&c->id); if(c->view) glDeleteTextures(1,&c->view); free(c); c=rt0->lay=NULL; g_fb_sig_ok=0; g_tmap_gen++; }
  u32 W0=SC(w), H0=SC(h);
  if(!c){ u64 ct0=plat_ns(); g_tmap_gen++; c=calloc(1,sizeof *c); c->gva=gva; c->w=w; c->h=h; c->d=d; c->levels=levels; c->target=target; c->f=rt0->f; c->fkey=rt0->fkey; c->is_rt=1; c->bl=1; c->bh=bh;
    c->swz[0]=GL_RED; c->swz[1]=GL_GREEN; c->swz[2]=GL_BLUE; c->swz[3]=GL_ALPHA;
    glGenTextures(1,&c->id); glBindTexture(target,c->id);
    if(target==GL_TEXTURE_CUBE_MAP || target==GL_TEXTURE_2D) glTexStorage2D(target,levels,rt0->f.ifmt,W0,H0); else glTexStorage3D(target,levels,rt0->f.ifmt,W0,H0,d);
    glTexParameteri(target,GL_TEXTURE_MAX_LEVEL,0); c->crop_gen=~0u; c->stable=0; rt0->lay=c; mb_reset();
    static int said; if(said<6){ said++; LOG("gpu: %s %ux%u (%u layers, %u mips) assembled from its render targets (%llx)\n",target==GL_TEXTURE_CUBE_MAP? "cubemap":target==GL_TEXTURE_2D? "mip chain":"array",w,h,d,levels,(unsigned long long)gva); } lay_crt_t+=plat_ns()-ct0; }
  /* signature: which RTs exist and their write counters */
  u64 sigz0=plat_ns();
  u32 sig=2166136261u; int maxl=-1, anyvol=0;
  for(u32 l=0;l<levels;l++){ int all=1;
    for(u32 y=0;y<d;y++){ int ly; Tex* r=lay_src(gva+loff[l],lsz,y,&ly); u32 lw=w>>l, lh=h>>l; if(!lw) lw=1; if(!lh) lh=1;
      /* tiny mips get rendered into RTs padded to a GOB row (64 bytes), e.g. 8x4 / 8x2 for the 4x4 / 2x2 mips of an RGBA16F chain */
      u32 gobpx= rt0->f.bpp? 64u/rt0->f.bpp : 16u; if(!gobpx) gobpx=1;
      if(r && r->target==GL_TEXTURE_2D && (r->w==lw || (l>0 && r->w>=lw && (r->w<lw*2 || r->w<=gobpx))) && (r->h==lh || (l>0 && r->h>=lh && r->h<lh*2)) && r->f.ifmt==rt0->f.ifmt){ sig=(sig^(r->wgen+y*31+l*977+(ly>=0? 0x5000u : 0u)))*16777619u; sig=(sig^(u32)(uintptr_t)r)*16777619u; if(ly>=0) anyvol=1; } else all=0; }
    if(!all) break; maxl=(int)l; }
  lay_sig_t+=plat_ns()-sigz0;
  static int laydbg=-1; if(laydbg<0) laydbg=getenv("SWR_LAYDBG")!=NULL;
  if(laydbg){ static int n; if(n<3){ n++; LOG("laydbg gva=%llx lsz=%llx bh=%u levels=%u maxl=%d\n",(unsigned long long)gva,(unsigned long long)lsz,bh,levels,maxl);
      for(u32 l=0;l<levels;l++) for(u32 y=0;y<d;y++){ u64 a=gva+(u64)y*lsz+loff[l]; Tex* r=tex_find_rt(a); LOG("  l%u c%u %llx -> %s %ux%u\n",l,y,(unsigned long long)a,r?"rt":"-",r?r->w:0,r?r->h:0); }
      for(int k=0;k<TEXH;k++) for(Tex* r=texh[k];r;r=r->next) if(r->is_rt && r->w<=64 && r->h<=64) LOG("  RT %llx %ux%u\n",(unsigned long long)r->gva,r->w,r->h); } }
  if(maxl<0) return NULL;   /* missing faces -> normal path */
  if(c->crop_gen!=sig){
    int col=!rt0->f.depth && !rt0->f.is_int;
    for(int pass=0;pass<2 && !lay_over;pass++){
      if(pass) memset(c->lsig,0,sizeof c->lsig);
      for(int l=0;l<=maxl;l++){
        /* only the levels whose render targets changed: a downsample chain (Prime 4's 1024x512 bloom/exposure pyramid,
           11 levels) is drawn a level at a time and read between levels, so recopying every level each time was
           1+2+..+11 copies a chain, ~128 a frame, and the driver submitted its command stream for each one: 125 submits a
           frame in play against 4 without them, and the frames of 30-40 ms */
        u32 ls_cur=0;
        { u32 ls=2166136261u; for(u32 y=0;y<d;y++){ int ly; Tex* r=lay_src(gva+loff[l],lsz,y,&ly); ls=(ls^(r->wgen+y*31+(ly>=0? 0x5000u : 0u)))*16777619u; ls=(ls^(u32)(uintptr_t)r)*16777619u; }
          ls|=1; if(c->lsig[l]==ls) continue; ls_cur=ls; }
        /* build 26: the level is marked copied only once its copies are issued, and the frame budget is
           checked around every level, so a stop leaves the rest pending for the next frame */
        if(lay_budget_over()){ lay_over=1; break; }
        u64 cpyz0=plat_ns();
        /* every layer of the level from one RT drawn with all layers (the probe blend's cube faces): one copy of all of
           them. A copy per face, all levels, for each blend was ~120 copies a frame, and the driver submitted its command
           stream for each one: 125 submits a frame in play against 4 without them, and the 30-40 ms frames */
        { int ly0; Tex* r0=lay_src(gva+loff[l],lsz,0,&ly0); int whole= ly0==0 && r0 && r0->vol && r0->vol->d>=d;
          for(u32 y=1;y<d && whole;y++){ int ly; Tex* r=lay_src(gva+loff[l],lsz,y,&ly); if(r!=r0 || ly!=(int)y) whole=0; }
          if(whole){ u32 cw=W0>>l, ch=H0>>l; if(!cw) cw=1; if(!ch) ch=1; u32 rw=SC(r0->w), rh=SC(r0->h); if(rw<cw) cw=rw; if(rh<ch) ch=rh;
            p_cis(r0->vol->id,GL_TEXTURE_2D_ARRAY,0,0,0,0,c->id,target,l,0,0,0,(GLsizei)cw,(GLsizei)ch,(GLsizei)d);
            g_lay_copies++; g_lay_copy_tot++; c->lsig[l]=ls_cur; lay_cpy_t+=plat_ns()-cpyz0;
            if(lay_budget_over()){ lay_over=1; break; }
            continue; } }
        int stopped=0;
        for(u32 y=0;y<d;y++){ int ly; Tex* r=lay_src(gva+loff[l],lsz,y,&ly);
          u32 cw=W0>>l, ch=H0>>l; if(!cw) cw=1; if(!ch) ch=1; u32 rw=SC(r->w), rh=SC(r->h); if(rw<cw) cw=rw; if(rh<ch) ch=rh;
          if(ly>=0) p_cis(r->vol->id,GL_TEXTURE_2D_ARRAY,0,0,0,ly,c->id,target,l,0,0,(GLint)y,(GLsizei)cw,(GLsizei)ch,1);
          else lvl_copy(r->id,c->id,target,l,(int)y,(GLsizei)cw,(GLsizei)ch,col);
          g_lay_copies++; g_lay_copy_tot++;
          if(lay_budget_over()){ stopped=1; break; } }
        lay_cpy_t+=plat_ns()-cpyz0;
        if(stopped){ lay_over=1; break; }
        c->lsig[l]=ls_cur; }
      /* sanity check the first few chains: center of level 1 must match its source RT. if the driver dropped the
         copy, switch to blits for good */
      static int nchk; if(pass || g_lvl_mode || !col || maxl<1 || anyvol || nchk>=6) break;
      /* build 27: the check's two 1x1 glReadPixels serialize everything the frame queued behind them
         (a mid-load check measured 179.8 ms of pure flush on 2026-12-24, named by the slow-call line); only
         spend it on a quiet frame, when the queue is near empty and the flush is cheap.
         Build 30: the FIRST chain always checks (bounds the safety net to one bounded hit per
         session) so permanently-busy frames cannot starve the driver-copy net all session;
         later chains stay quiet-only.
         SWR_LAY_CHECK=1: check every chain like builds 21-26, =0: never check */
      { static int chkmode; if(!chkmode){ const char* ce=getenv("SWR_LAY_CHECK"); chkmode= ce&&ce[0]? atoi(ce)+1 : 3; }
        if(chkmode==3 && g_lay_copies>8 && nchk>=1) break;
        if(chkmode==1) break; }
      nchk++;
      Tex* r1=tex_find_rt(gva+loff[1]); u32 cw=W0>>1, ch=H0>>1; u32 rw=SC(r1->w), rh=SC(r1->h); if(rw<cw) cw=rw; if(rh<ch) ch=rh; if(!cw||!ch) break;
      float a4[4]={0}, b4[4]={0}; GLint px=(GLint)cw/2, py=(GLint)ch/2;
      { u64 rz0=plat_ns(); lvl_read1(r1->id,GL_TEXTURE_2D,0,0,px,py,a4); lvl_read1(c->id,target,1,0,px,py,b4); lay_rd_t+=plat_ns()-rz0; }
      int same=1; for(int k=0;k<4;k++){ float e=a4[k]-b4[k]; if(e<0) e=-e; float m=a4[k]<0? -a4[k] : a4[k]; if(e>0.02f+0.02f*m) same=0; }
      if(same) break;
      g_lvl_mode=1; LOG("gpu: mip level copy check failed in game (%.3f %.3f %.3f -> %.3f %.3f %.3f): copies switched to blits\n",a4[0],a4[1],a4[2],b4[0],b4[1],b4[2]); }
    if(lay_over){ g_lay_defer++; c->defer_n++;
      if(c->defer_n<=3){ LOG("gpu: layered %ux%u at %llx deferred by the frame budget (resume next frame; defer #%u)\n",w,h,(unsigned long long)gva,c->defer_n); } }
    else { u64 genz0=plat_ns();
    /* mips the game didn't render itself: generate them from the last real one. SMO samples its env cubemaps
       at LOD 5 (diffuse) and roughness*5 (spec, RGBM); with only level 0 those get the sharp image. a box chain
       isn't the game's prefilter but it's way closer than nothing */
    int topl=maxl; static int nogen=-1; if(nogen<0) nogen=getenv("SWR_NO_CUBE_MIPGEN")!=NULL;
    if(maxl<(int)levels-1 && !nogen && !rt0->f.is_int && !rt0->f.depth && (target==GL_TEXTURE_CUBE_MAP || target==GL_TEXTURE_2D_ARRAY || target==GL_TEXTURE_2D)){
      lvl_gen(c->id,target,maxl,(int)levels,d,W0,H0); topl=(int)levels-1; mb_reset();
      static int said; if(said<8){ said++; LOG("gpu: %s %ux%u at %llx: %d of %u mips rendered by the game, the rest generated\n",target==GL_TEXTURE_CUBE_MAP? "cubemap":target==GL_TEXTURE_2D? "mip chain":"array",w,h,(unsigned long long)gva,maxl+1,levels); } }
    if((int)c->stable!=topl){ glBindTexture(target,c->id); glTexParameteri(target,GL_TEXTURE_MAX_LEVEL,topl); c->stable=(u32)topl; mb_reset(); }
    lay_gen_t+=plat_ns()-genz0;
    if(c->defer_n){ static int rsaid; if(rsaid<6){ rsaid++; LOG("gpu: layered %ux%u at %llx resumed and completed after %u deferrals (MAX_LEVEL now %d)\n",w,h,(unsigned long long)gva,c->defer_n,(int)topl); } c->defer_n=0; }
    c->crop_gen=sig; st_lay_copy++; } }
  { static int slow=-1; if(slow<0){ const char* e=getenv("SWR_LAY_SLOW_MS"); slow= e&&e[0]? atoi(e) : 50; if(slow<0) slow=0; }
    u64 dt=plat_ns()-lay_z;
    if(slow && dt>(u64)slow*1000000ull){ static int said; if(said<24){ said++;
      LOG("gpu: layered %s %ux%u (%u layers, %u mips) at %llx slow: %.1f ms = sig %.1f + copies %.1f (%u issued, %u this frame) + mip generation %.1f + storage %.1f + readback %.1f%s\n",
        target==GL_TEXTURE_CUBE_MAP? "cubemap":target==GL_TEXTURE_2D? "mip chain":"array",w,h,d,levels,(unsigned long long)gva,dt/1e6,
        lay_sig_t/1e6,lay_cpy_t/1e6,g_lay_copies-lay_copies0,g_lay_copies,lay_gen_t/1e6,lay_crt_t/1e6,lay_rd_t/1e6, lay_over? " (frame budget stop, rest next frame)":""); } } }
  c->last_used=g_frame; rt0->last_used=g_frame; return c; }
/* startup driver checks for the stuff the post-processing relies on. results go to the log as
   "gpu: driver check". each test writes a known color and reads it back */
static GLuint st_prog, st_samp, st_out, st_ofbo;

static int st_near(const float* a, const float* b, int n){ for(int i=0;i<n;i++){ float d=a[i]-b[i]; if(d<0) d=-d; if(d>0.03f || a[i]!=a[i]) return 0; } return 1; }

static void st_clear_level(GLuint tex, int level, const float* c){
  glBindFramebuffer(GL_DRAW_FRAMEBUFFER,g_dfbo); glFramebufferTexture2D(GL_DRAW_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,tex,level);
  { GLenum b=GL_COLOR_ATTACHMENT0; glDrawBuffers(1,&b); } glClearBufferfv(GL_COLOR,0,c);
  glFramebufferTexture2D(GL_DRAW_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,0,0); }

/* draw one pixel sampling tex at a fixed lod (min=max=lod, like the bloom passes) and return it */
static void st_sample(GLuint tex, float lod, float* out){
  glSamplerParameterf(st_samp,GL_TEXTURE_MIN_LOD,lod); glSamplerParameterf(st_samp,GL_TEXTURE_MAX_LOD,lod);
  glBindFramebuffer(GL_FRAMEBUFFER,st_ofbo); { GLenum b=GL_COLOR_ATTACHMENT0; glDrawBuffers(1,&b); } glViewport(0,0,1,1);
  glUseProgram(st_prog); glActiveTexture(GL_TEXTURE0); glBindTexture(GL_TEXTURE_2D,tex); glBindSampler(0,st_samp);
  glBindVertexArray(g_scratch_vao); glDrawArrays(GL_TRIANGLES,0,3);
  glReadBuffer(GL_COLOR_ATTACHMENT0); float px[4]={-9,-9,-9,-9}; glReadPixels(0,0,1,1,GL_RGBA,GL_FLOAT,px); memcpy(out,px,16);
  glBindSampler(0,0); glUseProgram(0); }

/* mip 1 filled from a separate RT, then sampled at lod 1 */
static int st_mip_copy(GLenum ifmt, int mode, float* got){
  static const float c0[4]={0.1f,0.1f,0.1f,1}, c1[4]={0.5f,0.25f,0.75f,1};
  GLuint dst, src; glGenTextures(1,&dst); glBindTexture(GL_TEXTURE_2D,dst); glTexStorage2D(GL_TEXTURE_2D,3,ifmt,8,8); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MAX_LEVEL,0);
  glGenTextures(1,&src); glBindTexture(GL_TEXTURE_2D,src); glTexStorage2D(GL_TEXTURE_2D,1,ifmt,4,4); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MAX_LEVEL,0);
  st_clear_level(dst,0,c0); st_clear_level(dst,1,c0); st_clear_level(src,0,c1);
  int om=g_lvl_mode; g_lvl_mode=mode; lvl_copy(src,dst,GL_TEXTURE_2D,1,0,4,4,1); g_lvl_mode=om;
  glBindTexture(GL_TEXTURE_2D,dst); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MAX_LEVEL,1);
  st_sample(dst,1.0f,got); glDeleteTextures(1,&dst); glDeleteTextures(1,&src);
  return st_near(got,c1,3); }

/* draw level 1, generate 2.., sample level 2 */
static int st_mip_gen(GLenum ifmt, float* got){
  static const float c0[4]={0.1f,0.1f,0.1f,1}, c1[4]={0.5f,0.25f,0.75f,1};
  GLuint t; glGenTextures(1,&t); glBindTexture(GL_TEXTURE_2D,t); glTexStorage2D(GL_TEXTURE_2D,3,ifmt,8,8); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MAX_LEVEL,0);
  st_clear_level(t,0,c0); st_clear_level(t,1,c1); st_clear_level(t,2,c0);
  lvl_gen(t,GL_TEXTURE_2D,1,3,1,8,8); glBindTexture(GL_TEXTURE_2D,t); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MAX_LEVEL,2);
  st_sample(t,2.0f,got); glDeleteTextures(1,&t);
  return st_near(got,c1,3); }

/* shader writes negative values to an SNORM target */
static int st_snorm(GLenum ifmt, int n, float* got){
  static const char* fs="#version 430 core\nout vec4 o; void main(){ o=vec4(-0.5,0.25,-1.0,0.75); }";
  static const char* vs="#version 430 core\nvoid main(){ vec2 p=vec2(float((gl_VertexID&1)*4-1),float((gl_VertexID>>1)*4-1)); gl_Position=vec4(p,0.0,1.0); }";
  static GLuint pr; if(!pr){ GLuint a=compile(GL_VERTEX_SHADER,vs,NULL,0), b=compile(GL_FRAGMENT_SHADER,fs,NULL,0); if(a&&b) pr=link2(a,b,0); if(!pr) return 1; }
  GLuint t, fb; glGenTextures(1,&t); glBindTexture(GL_TEXTURE_2D,t); glTexStorage2D(GL_TEXTURE_2D,1,ifmt,1,1);
  glGenFramebuffers(1,&fb); glBindFramebuffer(GL_FRAMEBUFFER,fb); glFramebufferTexture2D(GL_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,t,0);
  { GLenum b=GL_COLOR_ATTACHMENT0; glDrawBuffers(1,&b); }
  int ok=0; got[0]=got[1]=got[2]=got[3]=-9;
  if(glCheckFramebufferStatus(GL_FRAMEBUFFER)==GL_FRAMEBUFFER_COMPLETE){
    glViewport(0,0,1,1); glUseProgram(pr); glBindVertexArray(g_scratch_vao); glDrawArrays(GL_TRIANGLES,0,3);
    /* read back with a shader, glReadPixels can clamp fixed point to 0..1 */
    glUseProgram(0); glBindFramebuffer(GL_FRAMEBUFFER,0); st_sample(t,0.0f,got);
    static const float want[4]={-0.5f,0.25f,-1.0f,0.75f}; ok=st_near(got,want,n); }
  glUseProgram(0); glBindFramebuffer(GL_FRAMEBUFFER,0); glDeleteFramebuffers(1,&fb); glDeleteTextures(1,&t);
  return ok; }
int g_texoff_emul;

static void gl_selftest(void){
  /* non-constant texture offsets: NVIDIA takes them, the spec / AMD / Mesa don't */
  if(g_gles) g_texoff_emul=1;
  else { static const char* fs="#version 430 core\nlayout(binding=0) uniform sampler2D t; uniform int k; out vec4 o; void main(){ o=textureOffset(t,vec2(0.5),ivec2(bitfieldExtract(k,0,4),bitfieldExtract(k,4,4))); }";
    GLuint sh=compile(GL_FRAGMENT_SHADER,fs,NULL,0); g_texoff_emul= sh? 0 : 1; if(sh) glDeleteShader(sh);
    if(getenv("SWR_TEXOFF_EMUL")) g_texoff_emul=1;
    LOG("gpu: driver check: texture offsets from a register %s\n",g_texoff_emul? "refused by the driver: added to the coordinates instead" : "accepted"); }
  if(g_gles || !p_cis || getenv("SWR_NO_DRIVER_CHECK")) return;
  static const char* vs="#version 430 core\nvoid main(){ vec2 p=vec2(float((gl_VertexID&1)*4-1),float((gl_VertexID>>1)*4-1)); gl_Position=vec4(p,0.0,1.0); }";
  static const char* fs="#version 430 core\nlayout(binding=0) uniform sampler2D t; out vec4 o; void main(){ o=texture(t,vec2(0.5)); }";
  GLuint a=compile(GL_VERTEX_SHADER,vs,NULL,0), b=compile(GL_FRAGMENT_SHADER,fs,NULL,0); st_prog= a&&b? link2(a,b,0) : 0;
  if(!st_prog){ LOG("gpu: driver check skipped (test shader did not compile)\n"); return; }
  glDisable(GL_SCISSOR_TEST); glDisable(GL_FRAMEBUFFER_SRGB); glDisable(GL_BLEND); glDisable(GL_DEPTH_TEST); glDisable(GL_STENCIL_TEST); glDisable(GL_CULL_FACE); glColorMaski(0,1,1,1,1);
  glGenSamplers(1,&st_samp); glSamplerParameteri(st_samp,GL_TEXTURE_MIN_FILTER,GL_LINEAR_MIPMAP_LINEAR); glSamplerParameteri(st_samp,GL_TEXTURE_MAG_FILTER,GL_LINEAR);
  glSamplerParameteri(st_samp,GL_TEXTURE_WRAP_S,GL_CLAMP_TO_EDGE); glSamplerParameteri(st_samp,GL_TEXTURE_WRAP_T,GL_CLAMP_TO_EDGE);
  glGenTextures(1,&st_out); glBindTexture(GL_TEXTURE_2D,st_out); glTexStorage2D(GL_TEXTURE_2D,1,GL_RGBA32F,1,1);
  glGenFramebuffers(1,&st_ofbo); glBindFramebuffer(GL_FRAMEBUFFER,st_ofbo); glFramebufferTexture2D(GL_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,st_out,0);
  static const GLenum fmts[2]={GL_R11F_G11F_B10F,GL_RGBA16F}; static const char* fnm[2]={"R11G11B10F","RGBA16F"};
  float g[4]; int force=-1; { const char* e=getenv("SWR_LEVEL_COPY"); if(e) force=atoi(e); }
  /* copies into mip levels */
  int okm[2]={1,1};
  for(int m=0;m<2;m++) for(int k=0;k<2;k++){ int ok=st_mip_copy(fmts[k],m,g); okm[m]&=ok;
    LOG("gpu: driver check: mip level copy (%s, %s): %.2f %.2f %.2f -> %s\n",m? "blit" : "CopyImageSubData",fnm[k],g[0],g[1],g[2],ok? "ok" : "WRONG"); }
  g_lvl_mode= force>=0? (force? 1 : 0) : okm[0]? 0 : okm[1]? 1 : 0;
  /* mips generated from a level above 0 */
  int okg=1; for(int k=0;k<2;k++){ int ok=st_mip_gen(fmts[k],g); okg&=ok; LOG("gpu: driver check: mip generation from level 1 (%s): %.2f %.2f %.2f -> %s\n",fnm[k],g[0],g[1],g[2],ok? "ok" : "WRONG"); }
  if(!okg){ g_mipgen_manual=1; int okg2=1; for(int k=0;k<2;k++){ int ok=st_mip_gen(fmts[k],g); okg2&=ok; LOG("gpu: driver check: mip generation with blits (%s): %.2f %.2f %.2f -> %s\n",fnm[k],g[0],g[1],g[2],ok? "ok" : "WRONG"); }
    if(!okg2) g_mipgen_manual=0; }
  if(getenv("SWR_MIPGEN_BLIT")) g_mipgen_manual=1;
  /* SNORM render targets */
  int oks=st_snorm(GL_RGBA8_SNORM,4,g); LOG("gpu: driver check: SNORM render target: %.2f %.2f %.2f %.2f -> %s\n",g[0],g[1],g[2],g[3],oks? "ok" : "WRONG");
  if(!oks){ int okf=st_snorm(GL_RGBA16F,4,g); g_snorm_fb=okf; LOG("gpu: driver check: half float instead: %.2f %.2f %.2f %.2f -> %s\n",g[0],g[1],g[2],g[3],okf? "ok" : "WRONG"); }
  if(getenv("SWR_SNORM_FLOAT")) g_snorm_fb=1;
  LOG("gpu: driver check: mip level copies by %s, mip generation %s, SNORM targets %s\n",g_lvl_mode? "blit" : "CopyImageSubData",g_mipgen_manual? "with blits" : "by the driver",g_snorm_fb? "stored as half float" : "native");
  glDeleteFramebuffers(1,&st_ofbo); glDeleteTextures(1,&st_out); glDeleteProgram(st_prog);
  glBindFramebuffer(GL_FRAMEBUFFER,0); glBindVertexArray(0); glBindTexture(GL_TEXTURE_2D,0); glUseProgram(0);
  while(glGetError()!=GL_NO_ERROR){} }
/* texture for a TIC */
/* Big block-linear 3D textures are checked and updated a slab at a time (2^bd depth slices: one contiguous range of
   memory). Metroid Prime 4 keeps its lighting in six 1408x256x1008 brick volumes (180-360 MB each) and the CPU
   streams bricks into them as you move; each change re-uploaded the whole volume (54-138 ms, six in a row: the half-
   second hitches) and between the polled checks the new bricks were missing (dark boxes in the world). Now a few
   slabs are hashed every frame in turn (a full sweep in about 16 frames) and only the changed ones are uploaded.
   SWR_NO_SLABS=1: whole uploads as before */
static u64 st_slab_up, st_slab_ns;
/* fill: a new volume isn't uploaded whole but left to slab_poll, slab by slab under the per-frame budget (g_slab_bud).
   NVIDIA on Windows: a door or a load brings six such volumes at once, 210-450 ms each there even from ordinary memory,
   a 1.5-2 s freeze; filled over about two seconds instead, the lighting completes while the game keeps running.
   SWR_SLAB_FILL=0 / 1 turns it off / on anywhere, SWR_SLAB_MB the budget (8 MB a frame, about 13 ms on that card) */
static u64 g_slab_bud; static u32 g_slab_bud_frame; static int g_slab_fill=-1;
int g_opt_slab_min_mb=16, g_opt_slab_fill=-1, g_opt_slab_mb=8;   /* ini slab_min_mb / slab_fill / slab_mb */
/* The volumes are not contiguous in host memory (their uploads read them piecewise): a slab is hashed page by page then,
   one word in 16 like fast_hash samples. With only the contiguous case handled every slab hashed to 0, no brick the game
   streamed in was ever seen, and a new area's lighting stayed empty: the arm cannon and everything lit by the volumes
   (entry 0 of the light list, the player's position) black after the Fury Green cutscene */
static u64 slab_hash(Tex* t, u32 i){ u64 a=t->gva+(u64)i*t->slb; u8* p=gmem_ptr(a,t->slb); if(p) return fast_hash(p,t->slb,1);
  u64 h=0x9E3779B97F4A7C15ull;
  for(u64 o=0;o<t->slb;){ u64 g=a+o, n=0x1000-(g&0xFFF); if(n>t->slb-o) n=t->slb-o; u64 cpu=gmmu_translate(g);
    if(cpu){ const u64* q=(const u64*)GP(cpu); for(u64 k=0;k<n/8;k+=16) h=(h^q[k])*0x100000001B3ull; } else h=(h^o)*0x100000001B3ull;
    o+=n; }
  return h; }
static int slab_setup(Tex* t, int fill){
  static int off=-1; if(off<0) off=getenv("SWR_NO_SLABS")!=NULL;
  /* ini slab_min_mb: 19 MB volumes, re-uploaded whole five in a row at a door, were 250-350 ms freezes (MEASURED
     2026-11-09, 47 uploads of 50-70 ms in the intro). Was 32 MB, which they just missed */
  extern int g_opt_slab_min_mb;
  if(off || t->slh || t->target!=GL_TEXTURE_3D || t->levels!=1 || !t->bl || t->size<((u64)g_opt_slab_min_mb<<20) || t->f.astc || t->f.dec) return 0;
  const GlFmt* f=&t->f; u32 tw=(t->w+f->bw-1)/f->bw, th=(t->h+f->bh-1)/f->bh, rowb=tw*f->bpp, lbh=0;
  u64 lsz=bl_level_size(t->w,t->h,t->d,f,t->bh,t->bd,0,&lbh);
  u32 lbd=t->bd; while(lbd>0 && t->d<=(1u<<(lbd-1))) lbd--;
  u32 gx=(rowb+63)/64, gy=(th+7)/8; u64 gys=((u64)(gy+(1u<<lbh)-1)>>lbh)<<lbh;
  u64 sb=(u64)gx*gys*((u64)1<<lbd)*512; u32 n= sb? (u32)(lsz/sb) : 0;
  if(!sb || (u64)n*sb!=lsz || n<2 || (u64)n<<lbd < t->d){ static int nd; if(nd<8){ nd++; LOG("slab layout mismatch: lsz %llu slab %llu n %u lbh %u lbd %u\n",(unsigned long long)lsz,(unsigned long long)sb,n,lbh,lbd); } return 0; }
  t->slh=malloc((size_t)n*8); if(!t->slh) return 0;
  t->nsl=n; t->slb=sb; t->slz=1u<<lbd; t->sl_lbh=lbh; t->sl_lbd=lbd; t->sl_rowb=rowb; t->sl_th=th; t->slcur=0;
  for(u32 i=0;i<n;i++) t->slh[i]= fill? slab_hash(t,i)^1 : slab_hash(t,i);   /* fill: every slab differs, so each is uploaded */
  static int said; if(said<8){ said++; LOG("gpu: 3D texture %ux%ux%u at %llx (%llu MB) is updated by slab: %u slabs of %u slices%s\n",t->w,t->h,t->d,(unsigned long long)t->gva,(unsigned long long)(t->size>>20),n,t->slz,fill? ", filled over the next frames" : ""); }
  return 1; }
static void slab_upload(Tex* t, u32 i){
  u32 z0=i*t->slz, nz=t->slz; if(z0>=t->d) return; if(z0+nz>t->d) nz=t->d-z0;
  u64 sa=t->gva+(u64)i*t->slb; u8* src=gmem_ptr(sa,t->slb), *own=NULL;
  if(!src){ own=malloc(t->slb); if(!own) return; gmem_read_par(sa,own,t->slb); src=own; }   /* not contiguous: read it in pieces */
  size_t n=(size_t)t->sl_rowb*t->sl_th*nz; u8* lin=malloc(n); if(!lin){ free(own); return; }
  DsJob dj={lin,src,t->slb,t->sl_rowb,t->sl_th,t->sl_lbh,t->sl_lbd}; pf_run(ds_rows,&dj,nz*t->sl_th,(u32)((256u<<10)/(t->sl_rowb? t->sl_rowb : 1)));
  glBindTexture(GL_TEXTURE_3D,t->id); glPixelStorei(GL_UNPACK_ALIGNMENT,1); glPixelStorei(GL_UNPACK_ROW_LENGTH,0);
  if(t->f.compressed && g_vtc && nz>1 && vtc_fmt(t->f.ifmt) && t->f.bpp){   /* NVIDIA's 4x4x4 order (g_vtc); slabs start at multiples of 16 slices */
    u8* v=malloc(n); if(v){ vtc_order(lin,v,t->sl_rowb/t->f.bpp,t->sl_th,nz,t->f.bpp); free(lin); lin=v; } }
  if(t->f.compressed) glCompressedTexSubImage3D(GL_TEXTURE_3D,0,0,0,(GLint)z0,t->w,t->h,nz,t->f.ifmt,(GLsizei)n,lin);
  else glTexSubImage3D(GL_TEXTURE_3D,0,0,0,(GLint)z0,t->w,t->h,nz,t->f.fmt,t->f.type,lin);
  free(lin); free(own); mb_reset(); st_slab_up++; }
/* check k slabs from the cursor (k = all when the whole texture may have changed) */
static void slab_poll(Tex* t, u32 k){
  u64 t0=plat_ns(); if(k>t->nsl) k=t->nsl; u32 changed=0;
  if(g_slab_bud_frame!=g_frame){ g_slab_bud_frame=g_frame; const char* e=getenv("SWR_SLAB_MB"); g_slab_bud= g_slab_fill? (u64)(e? atoi(e) : 8)<<20 : ~0ull; }
  for(u32 q=0;q<k;q++){ u32 i=t->slcur; u64 h=slab_hash(t,i);
    if(h!=t->slh[i]){ if(g_slab_bud<t->slb) break;   /* this frame's budget is spent: the next frame goes on from this slab */
      g_slab_bud-=t->slb; t->slh[i]=h; slab_upload(t,i); changed++; }
    t->slcur=(t->slcur+1)%t->nsl; }
  if(changed){ t->zero3d=0; static int said; if(said<12){ said++; LOG("gpu: 3D texture %ux%ux%u at %llx: %u of %u slabs changed, uploaded those (%.1f ms)\n",t->w,t->h,t->d,(unsigned long long)t->gva,changed,t->nsl,(plat_ns()-t0)/1e6); } }
  st_slab_ns+=plat_ns()-t0; }
static Tex* tex_from_tic_(u32* tic);
extern u64 video_write_generation(void);
extern u64 video_surface_generation(const u8*,u64);
static struct { u64 video_gen; u32 gen, frame; u32 tic[8]; Tex* t; } g_tdc[512];
extern u64 g_draws;
static u64 st_tdc_hit, st_tdc_miss;

static Tex* tex_from_tic(u32* tic){
  u32 k=(tic[1]^(tic[1]>>9)^tic[0]^(tic[2]<<7)^tic[4]^(tic[5]<<3))&511;
  static int off=-1; if(off<0) off=getenv("SWR_NO_TEX_MEMO")!=NULL;
  u64 video_gen=video_write_generation();
  if(!off && g_tdc[k].video_gen==video_gen && g_tdc[k].gen==g_tmap_gen && g_tdc[k].frame==(u32)g_frame && !memcmp(g_tdc[k].tic,tic,32)){ st_tdc_hit++; return g_tdc[k].t; }
  Tex* t=tex_from_tic_(tic); st_tdc_miss++;
  /* tex_from_tic_ may have bumped the generation itself, cache under the new one */
  g_tdc[k].video_gen=video_gen; g_tdc[k].gen=g_tmap_gen; g_tdc[k].frame=(u32)g_frame; memcpy(g_tdc[k].tic,tic,32); g_tdc[k].t=t; return t; }

/* Depth-stencil render targets the 2D engine copies to another surface, which a shader then samples as G24R8 / G8R24
   (TIC 0x0E / 0x0D: the depth bits in one component, the stencil in the other). Prime 4's scan visor does this to read
   its stencil (bit 7 = scannable) per pixel; the copy went through guest memory, which never has the GPU's depth, and
   0x0E isn't a format we sample, so the scan never found its target. The copy is now made on the GPU into a
   depth-stencil texture kept under the destination address, and those TICs get that texture (read as stencil) */
typedef struct { u64 addr; Tex* t; } DsAlias; static DsAlias g_dsa[8]; static int g_ndsa;
static Tex* dsa_find(u64 a){ for(int i=0;i<g_ndsa;i++) if(g_dsa[i].addr==a) return g_dsa[i].t; return NULL; }
static int dsa_copy(Tex* st, u64 dst, u32 w, u32 h){
  if(!p_cis || getenv("SWR_NO_DS_ALIAS")) return 0;
  int k=-1; for(int i=0;i<g_ndsa;i++) if(g_dsa[i].addr==dst) k=i;
  Tex* t= k>=0? g_dsa[k].t : NULL;
  if(t && (t->w!=w || t->h!=h || t->f.ifmt!=st->f.ifmt)){ glDeleteTextures(1,&t->id); if(t->sview) glDeleteTextures(1,&t->sview); free(t); t=NULL; g_dsa[k].t=NULL; }
  if(!t){ t=calloc(1,sizeof *t); t->gva=dst; t->w=w; t->h=h; t->d=1; t->levels=1; t->target=GL_TEXTURE_2D; t->f=st->f; t->fkey=st->fkey; t->is_rt=1;
    t->swz[0]=GL_RED; t->swz[1]=GL_GREEN; t->swz[2]=GL_BLUE; t->swz[3]=GL_ALPHA;
    glGenTextures(1,&t->id); glBindTexture(GL_TEXTURE_2D,t->id); glTexStorage2D(GL_TEXTURE_2D,1,st->f.ifmt,SC(w),SC(h)); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MAX_LEVEL,0);
    if(k<0){ if(g_ndsa<8) k=g_ndsa++; else k=0; } g_dsa[k].addr=dst; g_dsa[k].t=t; g_tmap_gen++;
    static int said; if(said<8){ said++; LOG("gpu: depth-stencil %ux%u (of %ux%u) at %llx copied by the 2D engine to %llx: kept on the GPU for shaders that read it\n",w,h,st->w,st->h,(unsigned long long)st->gva,(unsigned long long)dst); } }
  p_cis(st->id,GL_TEXTURE_2D,0,0,0,0,t->id,GL_TEXTURE_2D,0,0,0,0,(GLsizei)SC(w),(GLsizei)SC(h),1);
  t->wgen++; t->wtick=++g_wtick; t->last_used=g_frame; return 1; }

static Tex* tex_from_tic_(u32* tic){
  u64 gva=((u64)(tic[2]&0xFFFF)<<32)|tic[1];
  if(g_ndsa){ u32 ff=tic[0]&0x7F; if(ff==0x0D || ff==0x0E || ff==0x29 || ff==0x2A){ Tex* da=dsa_find(gva); if(da){ da->last_used=g_frame; return da; } } }   /* depth-stencil copied by the 2D engine */
  u32 hv=(tic[2]>>21)&7; int bl= hv==3||hv==4;
  u32 w=(tic[4]&0xFFFF)+1, h=(tic[5]&0xFFFF)+1, d=((tic[5]>>16)&0x3FFF)+1; u32 type=(tic[4]>>23)&0xF;
  int srgb=(tic[4]>>22)&1; u32 levels=((tic[3]>>28)&0xF)+1;
  u32 bh=(tic[3]>>3)&7, bd=(tic[3]>>6)&7, pitch=bl? 0 : ((tic[3]&0xFFFF)<<5);
  if(type==0 || type==4) h=1;
  if(type==3){ d=6; } else if(type==8){ d=d*6; }
  GlFmt f=tic_format(tic[0],srgb);
  /* garbage TIC (bad format, null address, silly size): return null instead of trying to upload
     hundreds of MB of junk */
  if(!f.bpp || !gva || w>16384 || h>16384 || d>2048 || levels>15){ return NULL; }
  /* a pitch shorter than a row (header version 0 texture buffers keep the width's high half there)
     would make the upload copy rows past the end of what it read */
  if(!bl){ u32 rowb=((w+f.bw-1)/f.bw)*f.bpp; if(pitch<rowb) pitch=rowb; }
  { u64 est=(u64)w*h*(type==2? d : (d>0? d : 1))*(f.compressed? 1 : f.bpp); if(est>(512ull<<20)) return NULL; }
  u32 fkey=(tic[0]&0x7FFFF)|(srgb<<31);
  /* there's an RT at that address, use it */
  Tex* rt=tex_find_rt(gva);
  if(rt && rt->frame_checked!=g_frame){ rt->frame_checked=g_frame; if(rt_sig(gva)!=rt->hash){ rt->gva=~0ull; rt=NULL; g_tmap_gen++; } }
  if(rt && rt->vol && rt->w==w && rt->h==h && d<=rt->vol->d && ((type==2 && rt->vol->target==GL_TEXTURE_3D) || ((type==5 || type==1) && rt->vol->target==GL_TEXTURE_2D_ARRAY))){
    rt->vol->last_used=g_frame; return rt->vol; }
  /* 3D TIC over a 2D RT: build from slices if they're all RTs, else the data is in memory */
  if(rt && type==2 && d>1 && !f.compressed && !f.astc){ u64 z0=plat_ns(); Tex* v=vol_from_slices(rt,gva,w,h,d,f,bh,bd); st_tb_vol+=plat_ns()-z0; if(v) return v; rt=NULL; }
  else if(rt && type==2 && d>1) rt=NULL;
  if(rt && !f.compressed && !f.astc && rt->target==GL_TEXTURE_2D && rt->w==w && rt->h==h && (type==3 || type==8 || (type==5 && d>1))){
    GLenum lt= type==3? GL_TEXTURE_CUBE_MAP : type==8? GL_TEXTURE_CUBE_MAP_ARRAY : GL_TEXTURE_2D_ARRAY;
    u64 z0=plat_ns(); Tex* lc=layered_from_rts(rt,gva,w,h,d,levels,lt,f,fkey,bl,bh,bd); st_tb_lay+=plat_ns()-z0; if(lc) return lc; }
  /* mipped 2D TIC over an RT: the game renders each mip to its own RT and picks one via the sampler LOD clamp
     (SMO bloom: 160x180, 5 mips, read at lod 1..4). returning just level 0 makes every blur pass read the
     sharp image */
  if(rt && type==1 && levels>1 && d==1 && !f.compressed && !f.astc && rt->target==GL_TEXTURE_2D && rt->w==w && rt->h==h && !rt->f.depth && !getenv_cached_nomip()){
    u64 z0=plat_ns(); Tex* lc=layered_from_rts(rt,gva,w,h,1,levels,GL_TEXTURE_2D,f,fkey,bl,bh,bd); st_tb_lay+=plat_ns()-z0; if(lc) return lc; }
  if(rt && !f.compressed && !f.astc && rt->w>=w && rt->h>=h){ rt->last_used=g_frame; if(rt->w==w && rt->h==h) return rt; u64 z0=plat_ns(); Tex* cr=rt_crop(rt,w,h); st_tb_crop+=plat_ns()-z0; return cr; }   /* smaller view -> just that region */
  GLenum target=tex_target(type,d);
  if(target==GL_TEXTURE_CUBE_MAP && d!=6) target=GL_TEXTURE_2D_ARRAY;
  static int astc_sync=-1; if(astc_sync<0) astc_sync=getenv("SWR_ASTC_SYNC")!=NULL;
  if(f.astc && levels>1 && (g_has_astc || astc_sync)) levels=1;   /* the CPU path keeps the mips (background decode) */
  for(Tex* t=texh[hkey(gva)];t;t=t->next){
    if(t->gva==gva && t->w==w && t->h==h && t->d==d && t->fkey==fkey && t->target==target && !t->is_rt){
      t->last_used=g_frame;
      /* Video frames are explicit host writes; never delay them behind static-texture polling. */
      u64 vg=video_surface_generation(gmem_ptr(gva,1),t->size);
      if(vg){ if(vg!=t->video_gen){ tex_upload(t); t->video_gen=vg; t->frame_checked=g_frame; t->stable=0; } return t; }
      /* Diagnostic mode for gameplay: check CPU textures every frame without polling backoff. */
      if(getenv_cached_coherence()){ if(t->frame_checked!=g_frame){ t->frame_checked=g_frame; u64 hh=mem_hash(gva,t->size); if(hh!=t->hash){ t->hash=hh; tex_upload(t); } } return t; }
      if(t->slh){ if(t->frame_checked!=g_frame){ t->frame_checked=g_frame; slab_poll(t, tex_dma_dirty(&t->dgen,gva,t->size)? t->nsl : (t->nsl+15)/16); } return t; }
      if(t->frame_checked!=g_frame && tex_dma_dirty(&t->dgen,gva,t->size)){
        t->frame_checked=g_frame; u64 hq=plat_ns(); u64 hh=mem_hash(gva,t->size); st_tchk_ns+=plat_ns()-hq;
        if(hh!=t->hash){ t->hash=hh; tex_upload(t); t->stable=0; t->next_check=g_frame+4; }
        return t; }
      /* Dynamic-content refresh: small multi-level non-compressed buffers are refilled by the CPU (console NVN
         memory is shared, so no GPU op marks the write; the bloom/exposure source re-bound under several TIC
         sizes is one). The generic check below backs off to sampled hashes every 20-120 frames and shares a
         budget one streamed volume can exhaust, so these can stay black for minutes while effects sample them.
         They get a guaranteed full hash check every 4 frames on their own budget instead. SWR_NO_DYN_REFRESH=1: off */
      if(t->frame_checked!=g_frame && !t->slh && t->levels>1 && ((!t->f.astc && !t->f.compressed) || t->atmo) &&
         t->size>0 && t->size<=(8u<<20) && (i32)(g_frame-t->next_check)>=0 && !getenv_cached_dynrefresh()){
        static int dyn_said; if(!dyn_said){ dyn_said=1; LOG("gpu: dynamic-texture refresh active for small multi-level textures (SWR_NO_DYN_REFRESH=1 disables)\n"); }
        if(g_dyn_bud_frame!=g_frame){ g_dyn_bud_frame=g_frame; g_dyn_bud=32u<<20; }
        t->frame_checked=g_frame; t->next_check=g_frame+4;
        if(g_dyn_bud>=(i64)t->size){ g_dyn_bud-=(i64)t->size; st_tex_chk+=t->size;
          u64 hq=plat_ns(); u64 hh=mem_hash(gva,t->size); st_tchk_ns+=plat_ns()-hq;
          if(hh!=t->hash){ t->hash=hh; t->dyn_refreshes++; tex_upload(t); t->stable=0;   /* build 11: count the refresh BEFORE the re-upload, so the family ppm dumps written during it carry the new generation (_r1_) beside the creation-time ones (_r0_) instead of overwriting them */
            static int rsaid; if(rsaid<12){ rsaid++; LOG("gpu: %sdynamic texture %ux%u levels=%u at %llx: contents changed after upload, refreshed (%u so far)\n",t->atmo? "ATMO-FAMILY ":"",t->w,t->h,t->levels,(unsigned long long)t->gva,t->dyn_refreshes); } } }
        return t; }
      /* Build 21 provisional settling: a compressed texture whose guest bytes were not final at upload (the CPU fills shared NVN memory after the port uploads it, no DMA mark) is re-checked with a full hash every 4 frames on its own budget until the bytes come back identical twice, then it graduates to the normal backoff below. This is the black-Samus case: the generic path backs off to sampled hashes exactly during the load burst. SWR_NO_PROVISIONAL=1: off. Build 27: the cap went 8 MB -> 64 MB after the 2026-12-24 session: the black floor/wall/vine textures either settled "after 0 refresh(es)" or never entered the class at all above 8 MB, riding the blind sampled-hash backoff for the whole session */
      if(t->frame_checked!=g_frame && t->prov && !t->slh && t->size>0 && t->size<=(64u<<20) && (i32)(g_frame-t->next_check)>=0 && !getenv_cached_prov()){
        static int prov_said; if(!prov_said){ prov_said=1; LOG("gpu: provisional compressed-texture settling active (SWR_NO_PROVISIONAL=1 disables)\n"); }
        if(g_prov_bud_frame!=g_frame){ g_prov_bud_frame=g_frame; g_prov_bud=32u<<20; }
        t->frame_checked=g_frame; t->next_check=g_frame+4;
        if(g_prov_bud>=(i64)t->size){ g_prov_bud-=(i64)t->size; st_tex_chk+=t->size;
          u64 hq=plat_ns(); u64 hh=mem_hash(gva,t->size); st_tchk_ns+=plat_ns()-hq;
          if(hh!=t->hash){ t->hash=hh; t->prov_stable=0; if(t->prov==2) t->prov=1; t->dyn_refreshes++; tex_upload(t); t->stable=0;
            static int prov_said2; if(prov_said2<64){ prov_said2++; LOG("gpu: provisional texture %ux%u levels=%u at %llx: contents changed after upload, refreshed (%u so far)\n",t->w,t->h,t->levels,(unsigned long long)t->gva,t->dyn_refreshes); } }
          else { if(t->prov==2){ if(++t->prov_slow_n>=24){ t->prov=0;
                 static int prov_said5; if(prov_said5<12){ prov_said5++; LOG("gpu: provisional texture %ux%u at %llx: retired to normal checking after %u slow re-checks with no change\n",t->w,t->h,(unsigned long long)t->gva,t->prov_slow_n); } }
               else t->next_check=g_frame+getenv_prov_slow_frames(); }
             else if(++t->prov_stable>=2){ u32 slowf=getenv_prov_slow_frames();
               if(slowf){ t->prov=2; t->prov_slow_n=0; t->next_check=g_frame+slowf;
                 static int prov_said4; if(prov_said4<24){ prov_said4++; LOG("gpu: provisional texture %ux%u at %llx: bytes settled after %u refresh(es), slow re-check every %u frames (SWR_PROV_SLOW_S=0: old graduation)\n",t->w,t->h,(unsigned long long)t->gva,t->dyn_refreshes,slowf); } }
               else { t->prov=0;
                 static int prov_said3; if(prov_said3<64){ prov_said3++; LOG("gpu: provisional texture %ux%u at %llx: bytes settled after %u refresh(es), normal checking resumes\n",t->w,t->h,(unsigned long long)t->gva,t->dyn_refreshes); } } } } }
        return t; }
      /* change check: frequent at first, backs off while the texture stays the same, capped in MB per frame */
      if(t->frame_checked!=g_frame && (i32)(g_frame-t->next_check)>=0){
        if(g_tex_bud_frame!=g_frame){ g_tex_bud_frame=g_frame; g_tex_bud=24u<<20; }
        /* long-stable: cheap sampled check every 20 frames, sampled-hash check every 120 */
        if(g_nosample<0) g_nosample=getenv("SWR_NO_SAMPLE_CHECK")!=NULL;
        if(!g_nosample && t->stable>=40 && t->size>=16384 && (i32)(g_frame-t->tfull)<120){
          u64 hq=plat_ns(); u64 sh=sample_hash(gva,t->size); st_tchk_ns+=plat_ns()-hq; t->frame_checked=g_frame;
          if(sh==t->shash){ t->next_check=g_frame+20+((u32)(gva>>9)&7); return t; }
          t->stable=0; }
        if(g_tex_bud>0 || t->stable<4){ t->frame_checked=g_frame; g_tex_bud-=(i64)(t->size>>(t->size>65536? 1 : 0)); st_tex_chk+=t->size;
          u64 hq=plat_ns(); u64 hh=mem_hash(gva,t->size); st_tchk_ns+=plat_ns()-hq; if(hh!=t->hash){ t->hash=hh; tex_upload(t); t->stable=0; } else if(t->stable<100000) t->stable++;
          if(t->stable>=39 && t->size>=16384){ t->shash=sample_hash(gva,t->size); t->tfull=g_frame; }
          t->next_check=g_frame+(t->stable<4? 4 : t->stable<12? 8 : 20)+((u32)(gva>>9)&3); } }
      return t; } }
  { /* debug: a texture that lives inside an RT is being read from memory */
    static int nd; if(nd<24 && g_verbose>=2){ for(int k=0;k<TEXH && nd<24;k++) for(Tex* q=texh[k];q;q=q->next){ if(!q->is_rt || q->gva==~0ull) continue;
        u64 rsz=(u64)q->w*q->h*(q->f.bpp? q->f.bpp : 4);
        if(gva>=q->gva && gva<q->gva+rsz){ nd++; LOG("gpu: texture %ux%u fmt %x at %llx falls inside render target %llx %ux%u (+%llx)%s: read from memory\n",w,h,tic[0]&0x7F,(unsigned long long)gva,
            (unsigned long long)q->gva,q->w,q->h,(unsigned long long)(gva-q->gva),gva==q->gva? " and is larger than it" : ""); break; } } } }
  Tex* t=tex_create(gva,w,h,d,levels,target,f,fkey,bl,bh,bd,pitch,0);
  u64 sz=0; u32 dd= target==GL_TEXTURE_3D? d : 1; for(u32 l=0;l<levels;l++) sz+=bl? bl_level_size(w,h,dd,&f,bh,bd,l,NULL) : (u64)pitch*((h+f.bh-1)/f.bh);
  if(target!=GL_TEXTURE_3D) sz*=d;
  t->size=sz; t->hash=mem_hash(gva,sz); t->frame_checked=g_frame; t->last_used=g_frame; t->dgen=g_dma_gen;
  if(g_slab_fill<0){ const char* e=getenv("SWR_SLAB_FILL"); const char* ven=(const char*)glGetString(GL_VENDOR);
    int auto_on= ven && strstr(ven,"NVIDIA")? 1 : 0;   /* the Linux ports: same whole-volume stalls were measured here */
    g_slab_fill= e? atoi(e)!=0 : (g_opt_slab_fill>=0? g_opt_slab_fill!=0 : auto_on); }
  /* a big volume fills in slab by slab (slab_setup) and keeps a hash per slab: the whole-texture hash isn't used for it */
  int slf= g_slab_fill && slab_setup(t,1);
  if(!slf){ t->hash=mem_hash(gva,sz); tex_upload(t); slab_setup(t,0); }
  /* build 7: one-time content sample per multi-level memory texture: does the buffer hold data at upload time?
     The bloom/exposure source and the atmosphere/grade family (4x4, 64x64, 128-cube, ASTC and not) upload once at
     area load and are then never written by any GPU op, DMA or CPU change in the port; this says whether the
     uploaded bytes were black or full, which splits "starved inputs" from "mis-rendered inputs" for the veil.
     Capped at 40 lines and the first 2 MB per texture. */
  int atmo_fam= t->atmo;
  if(t->levels>1 && sz>0 && sz<=(8ull<<20)){ static int msaid, mfaid; int* mc= atmo_fam? &mfaid : &msaid; if(*mc<(atmo_fam? 200:40)){ (*mc)++;
    u64 sum=0, mx=0, n=0, cap=sz<(1ull<<21)? sz : (1ull<<21);
    for(u64 o=0;o<cap;o+=4096){ u8 b[64]; gmem_read(gva+o,b,64); for(int i=0;i<64;i++){ sum+=b[i]; n++; if(b[i]>mx) mx=b[i]; } }
    { u64 nz=0; for(u64 o=0;o<cap;o+=4096){ u8 b[64]; gmem_read(gva+o,b,64); for(int i=0;i<64;i++) if(b[i]) nz++; }
      int bi=g_blackcube_find(gva); if(bi>=0 && g_blackcube[bi].said<2 && n && (double)nz/(double)n>0.25){ g_blackcube[bi].said=2;   /* build 31: the re-create case; build 35: the fill test counts NONZERO bytes, not a byte average: the 141.17 misfire on 2026-12-26 was a byte average over COMPRESSED bytes, which says nothing about content; a re-created cube with real content has a large nonzero fraction even compressed, an all-black one does not */
        LOG("gpu: SKY-CUBE-FILLED at %llx: this address was marked SKY-CUBE-BLACK at an earlier upload and %.1f%% of the bytes sampled at THIS creation are nonzero (mean byte %.2f max %llu) = the game re-created it with real content; correlate with the moment the sky was bound\n",(unsigned long long)gva,100.0*(double)nz/(double)n,(double)sum/(double)n,(unsigned long long)mx); } }
    LOG("gpu: multi-level texture %ux%u levels=%u fmt=%x at %llx: %llu bytes sampled at creation, mean byte %.2f max %llu\n",
        w,h,levels,tic[0]&0x7FFFF,(unsigned long long)gva,(unsigned long long)n,n? (double)sum/(double)n : 0.0,(unsigned long long)mx); } }
  t->video_gen=video_surface_generation(gmem_ptr(gva,1),sz);
  return t; }

/* ============================================================ samplers */
typedef struct { u32 tsc[8]; GLuint id; } Samp;
static Samp samps[1024]; static int nsamps;

static GLenum wrap(u32 m){ switch(m){ case 0: return GL_REPEAT; case 1: return GL_MIRRORED_REPEAT; case 2: case 4: return GL_CLAMP_TO_EDGE; case 3: case 6: return GL_CLAMP_TO_BORDER;
  case 5: case 7: return g_gles? GL_MIRRORED_REPEAT : GL_MIRROR_CLAMP_TO_EDGE; } return GL_REPEAT; }
static short samp_ht[4096];

static GLuint sampler_get(const u32* tsc){
  u32 hk=2166136261u; for(int i=0;i<8;i++){ hk^=tsc[i]; hk*=16777619u; } hk&=4095;
  for(u32 j=hk;;j=(j+1)&4095){ int e=samp_ht[j]; if(!e) break; if(!memcmp(samps[e-1].tsc,tsc,32)) return samps[e-1].id; }
  GLuint s; glGenSamplers(1,&s);
  glSamplerParameteri(s,GL_TEXTURE_WRAP_S,wrap(tsc[0]&7)); glSamplerParameteri(s,GL_TEXTURE_WRAP_T,wrap((tsc[0]>>3)&7)); glSamplerParameteri(s,GL_TEXTURE_WRAP_R,wrap((tsc[0]>>6)&7));
  u32 mag=tsc[1]&3, min=(tsc[1]>>4)&3, mip=(tsc[1]>>6)&3;
  glSamplerParameteri(s,GL_TEXTURE_MAG_FILTER,mag==2? GL_LINEAR : GL_NEAREST);
  GLenum mf= min==2? (mip==3? GL_LINEAR_MIPMAP_LINEAR : mip==2? GL_LINEAR_MIPMAP_NEAREST : GL_LINEAR) : (mip==3? GL_NEAREST_MIPMAP_LINEAR : mip==2? GL_NEAREST_MIPMAP_NEAREST : GL_NEAREST);
  glSamplerParameteri(s,GL_TEXTURE_MIN_FILTER,mf);
  if((tsc[0]>>9)&1){ glSamplerParameteri(s,GL_TEXTURE_COMPARE_MODE,GL_COMPARE_REF_TO_TEXTURE); glSamplerParameteri(s,GL_TEXTURE_COMPARE_FUNC,GL_NEVER+((tsc[0]>>10)&7)); }
  { /* anisotropy: the game's (TSC bits 20-22), raised to ini anisotropy= on trilinear samplers (floors and walls at an
       angle), never on depth-compare ones; the same rule as the native Vulkan renderer (gpu/vk/texture.c) */
    extern int g_opt_aniso; u32 aniso=(tsc[0]>>20)&7; float af= aniso? (float)(1<<aniso) : 1.0f;
    if(g_opt_aniso>1 && (float)g_opt_aniso>af && min==2 && mag==2 && mip>=2 && !((tsc[0]>>9)&1)){
      static float maxaf; if(maxaf==0){ GLint m=0; glGetIntegerv(0x84FF,&m); maxaf= m>=1? (float)m : 1.0f; }   /* GL_MAX_TEXTURE_MAX_ANISOTROPY */
      af= (float)g_opt_aniso<maxaf? (float)g_opt_aniso : maxaf; }
    if(af>1) glSamplerParameterf(s,0x84FE,af); }
  float minl=(float)(tsc[2]&0xFFF)/256.f, maxl=(float)((tsc[2]>>12)&0xFFF)/256.f; glSamplerParameterf(s,GL_TEXTURE_MIN_LOD,minl); glSamplerParameterf(s,GL_TEXTURE_MAX_LOD,maxl);
  i32 bias=(i32)((tsc[1]>>12)&0x1FFF); if(bias&0x1000) bias|=~0x1FFF; if(!g_gles) glSamplerParameterf(s,GL_TEXTURE_LOD_BIAS,(float)bias/256.f);
  float bc[4]; { u32 b4[4]; memcpy(b4,&tsc[4],16); if(b4[3]&0x80000000u){ b4[3]&=0x7FFFFFFFu; glSamplerParameteri(s,0x8A48,0x8A4A); } memcpy(bc,b4,16); } glSamplerParameterfv(s,GL_TEXTURE_BORDER_COLOR,bc);   /* tsc[7] bit 31 = skip sRGB decode */
  if(nsamps<1024){ memcpy(samps[nsamps].tsc,tsc,32); samps[nsamps].id=s; nsamps++; u32 j=hk; while(samp_ht[j]) j=(j+1)&4095; samp_ht[j]=(short)nsamps; }
  return s; }

/* ============================================================ shaders and programs */
extern int g_glsl_version;
struct WJob;
typedef struct Sh { u64 hash; u32 key2; int stage; GLuint gl; ShaderInfo si; struct Sh* next; int failed; char* src;
  GLuint sp; GLint uloc; int sps; struct WJob* sj; u32 clen; u64 qh; float lu[4]; int lu_ok; u64 skey; int xfb; struct WJob* sj_up;
  GLuint pp; u64 pkey; u64 pt0; volatile int pflag; int pidx;   /* pp: one the driver is still compiling (sps 4) */
  u32 ia_req; u32 ia_last[64]; int ia_n; GLuint ia_sp; } Sh;   /* ia_req: the instanced attributes it was translated for, ia_last: the swr_iap last set on ia_sp (shader.h) */   /* sp: this shader's own separable program */
static Sh* shh[1024];
/* per-address cache. shader_hash walks the whole program (~50us per stage per draw on big shaders),
   within a submit a quick hash of the same range is enough */
typedef struct { u64 gva; u32 key2, epoch; int stage; Sh* s; } ShA;
static ShA sha[4096]; static u64 st_sh_fast;
static int g_sh_bind; static u32* g_last_r3d;
static int sh_cb_read(u32 idx, u32 off, u32* out);
static void sh_dump_cbs(u64 h);
static u64 shader_hash_ns,shader_translate_ns,shader_reuse_ns,shader_uniform_ns;
static u64 g_sh_tex_ns, g_sh_glw_ns;   /* in the draw's shader lookup: textures loaded to key a pixel shader, GL thread waits (slow-frame report) */
static u32 g_fs_rtk, g_fs_rtm, g_fs_rts;   /* FS integer output key */
static u32 g_vs_iak;   /* VS key: the draw's instanced attributes (shader.h swr_ia_mask), set around the vertex shader's shader_get */
static void aw_write(const char* path, const void* d, size_t n, int append);

/* common epilogue stuff: alpha test for FS, Y flip for VS */

#define TR_VER 5189   /* bump when the GLSL output changes, invalidates caches */
/* the file is named after the version: the loader stops at the first entry of another version, so a bump with a fixed
   name left every new entry unread behind the old ones (all shaders translated again each launch, the file growing) */
#define TR_HEX_(v) 0x##v##u
#define TR_STR_(v) #v
#define TR_HEX(v) TR_HEX_(v)
#define TR_STR(v) TR_STR_(v)
#define TR_VERSION TR_HEX(TR_VER)
#define TRANSLATED_PATH "shader_cache/translated_v" TR_STR(TR_VER) ".bin"
typedef struct {u32 idx,off,value;} TransDep;
typedef struct Translated {u64 key;ShaderInfo si;char*src;u32 ndep;TransDep dep[128];struct Translated*next;} Translated;
static Translated* translated[512];static u32 translated_count,translated_hits;
/* the store of shaders extracted from the game files (shader_extract.inc) */
extern int g_xs; static u32 g_xs_loaded; static void xs_open(void); static Translated* xs_lookup(u64 key); static void xs_store(u64 key,const ShaderInfo* si,const char* src);
static TransDep trans_dep[128];static u32 trans_ndep;static int trans_overflow;
static int trans_cb_read(u32 idx,u32 off,u32*out){
  int ok=sh_cb_read(idx,off,out);/* Record failed reads too: their availability can change. */
  if(!ok){trans_overflow=1;return 0;}
  if(trans_ndep<128)trans_dep[trans_ndep++]=(TransDep){idx,off,*out};else trans_overflow=1;
  return ok;
}
static void translated_put(Translated*t){u32 b=(u32)(t->key^(t->key>>32))&511;t->next=translated[b];translated[b]=t;translated_count++;}
static void translated_load(void){
  xs_open(); if(g_xs) return;   /* extracting: every shader is translated and stored, none taken from this cache */
  FILE*f=fopen(TRANSLATED_PATH,"rb");if(!f)return;
  for(;;){u32 hd[5];u64 key;if(fread(hd,sizeof hd,1,f)!=1)break;
    if(hd[0]!=0x544c4753||hd[1]!=TR_VERSION||hd[2]!=sizeof(ShaderInfo)||hd[3]>(8u<<20)||hd[4]>128||fread(&key,8,1,f)!=1)break;
    Translated*t=calloc(1,sizeof*t);t->key=key;t->ndep=hd[4];t->src=malloc((size_t)hd[3]+1);
    if(fread(&t->si,sizeof t->si,1,f)!=1||fread(t->dep,sizeof(TransDep),t->ndep,f)!=t->ndep||fread(t->src,1,hd[3],f)!=hd[3]){free(t->src);free(t);break;}
    t->src[hd[3]]=0;
    if(shader_glsl_stale(t->src)){free(t->src);free(t);continue;}   /* translated again by the current translator */
    translated_put(t);
  }fclose(f);if(translated_count)LOG("shaders: %u translated stages loaded before starting the game\n",translated_count);
}
static u64 translated_key(u64 hash,int stage,u32 key2,const ShaderInfo*input){
  extern int g_glsl_version,g_glsl_es,g_vs_layer_ext,g_rs_binding;
  /* Defaults preserve entries written by the first Windows cache build. */
  u64 config=(u32)(g_glsl_version^440)|((u64)(u32)g_glsl_es<<16)|((u64)(u32)(g_vs_layer_ext^1)<<20)|((u64)(u32)(g_rs_binding^83)<<24)|((u64)(getenv("SWR_NO_PRECISE_VS")!=NULL)<<56);
  u64 v[3]={hash,((u64)(u32)stage<<32)|key2,TR_VERSION};return fast_hash((const u8*)input,sizeof *input,0)^fast_hash((const u8*)v,sizeof v,0)^(config*0x9E3779B97F4A7C15ull);
}
static Translated*translated_get(u64 key){
  for(Translated*t=translated[(u32)(key^(key>>32))&511];t;t=t->next)if(t->key==key){
    int ok=1;for(u32 i=0;i<t->ndep;i++){u32 v;if(!sh_cb_read(t->dep[i].idx,t->dep[i].off,&v)||v!=t->dep[i].value){ok=0;break;}}
    if(ok){translated_hits++;return t;}
  }
  {Translated*t=xs_lookup(key);   /* extracted from the game files: read on first use */
   if(t){int ok=1;for(u32 i=0;i<t->ndep;i++){u32 v;if(!sh_cb_read(t->dep[i].idx,t->dep[i].off,&v)||v!=t->dep[i].value){ok=0;break;}} if(ok){translated_hits++;return t;}}}
  return NULL;
}
static void translated_save(u64 key,const ShaderInfo*si,const char*src){
  if(!src||trans_overflow)return;
  if(g_xs){xs_store(key,si,src);return;}   /* extracting: into the store, not kept in memory */
  u32 n=(u32)strlen(src);Translated*t=calloc(1,sizeof*t);t->key=key;t->si=*si;t->src=malloc((size_t)n+1);memcpy(t->src,src,(size_t)n+1);t->ndep=trans_ndep;memcpy(t->dep,trans_dep,t->ndep*sizeof(TransDep));translated_put(t);
  u32 hd[5]={0x544c4753,TR_VERSION,sizeof(ShaderInfo),n,t->ndep};size_t bytes=sizeof hd+8+sizeof *si+t->ndep*sizeof(TransDep)+n;u8*d=malloc(bytes),*q=d;
  memcpy(q,hd,sizeof hd);q+=sizeof hd;memcpy(q,&key,8);q+=8;memcpy(q,si,sizeof *si);q+=sizeof *si;memcpy(q,t->dep,t->ndep*sizeof(TransDep));q+=t->ndep*sizeof(TransDep);memcpy(q,src,n);
  aw_write(TRANSLATED_PATH,d,bytes,1);free(d);
}

/* NaN guard: a pixel shader's float outputs have NaN replaced by 0 before every return. A NaN written to an HDR target
   spreads through the blur and downsample passes into hard-edged black boxes over the whole view (Metroid Prime 4's
   sky and cliffs); real hardware does not pass them on like that. SWR_NO_NAN_GUARD=1: off */
/* debugging: SWR_DBG_FS=<hash>@<anchor text>@<vec4 expr> shows expr (taken right after the line holding anchor) as that
   pixel shader's output, to look at a shader's intermediate values on screen */
static char* sh_dbg(char* src, u64 h){
  const char* e=getenv("SWR_DBG_FS"); if(!e || !src) return src;
  char hs[20]; snprintf(hs,sizeof hs,"%016llx",(unsigned long long)h); if(strncmp(e,hs,16)||e[16]!='@') return src;
  const char* a=e+17; const char* at=strchr(a,'@'); if(!at) return src;
  char anc[256]; snprintf(anc,sizeof anc,"%.*s",(int)(at-a),a);
  char* p=strstr(src,anc); char* m=strstr(src,"void main"); if(!p||!m) { WARN("SWR_DBG_FS: anchor not found\n"); return src; }
  char* eol=strchr(p,'\n'); if(!eol) return src;
  size_t n=strlen(src)+strlen(at)*2+4096; char* o=malloc(n); size_t k=0;
  k+=snprintf(o+k,n-k,"%.*svec4 dbg_v=vec4(0);\n",(int)(m-src),src);
  k+=snprintf(o+k,n-k,"%.*s dbg_v=(%s);\n",(int)(eol+1-m),m,at+1);
  for(const char* q=eol+1;*q;){ if(!strncmp(q,"return;",7)){ k+=snprintf(o+k,n-k,"{frag_color0=dbg_v;return;}"); q+=7; } else o[k++]=*q++; if(k+64>n) break; }
  o[k]=0; LOG("SWR_DBG_FS: shader %s patched\n",hs); return o;
}
static char* sh_nan_guard(char* src){
  static int off=-1; if(off<0) off=getenv("SWR_NO_NAN_GUARD")!=NULL;
  if(off || !src) return src;
  char outs[512]=""; int o=0, any=0;
  for(int rt=0;rt<8;rt++){ char decl[64]; snprintf(decl,sizeof decl,"out vec4 frag_color%d;",rt);
    if(strstr(src,decl)){ o+=snprintf(outs+o,sizeof outs-o,"frag_color%d = mix(frag_color%d, vec4(0.0), isnan(frag_color%d)); ",rt,rt,rt); any=1; } }
  if(!any) return src;
  size_t n=0; for(const char* q=src;(q=strstr(q,"return;"));q+=7) n++;
  if(!n) return src;
  char* out=malloc(strlen(src)+n*(strlen(outs)+8)+16); char* w=out; const char* q=src;
  while(*q){ if(!strncmp(q,"return;",7)){ w+=sprintf(w,"{ %sreturn; }",outs); q+=7; } else *w++=*q++; }
  *w=0; free(src); return out; }
static char* sh_post(char* src, int stage){
  /* alpha test: discard before every return */
  if(stage==ST_FS && src && strstr(src,"out vec4 frag_color0")){ char* p=strstr(src,"void main(){"); if(p){ size_t pre=p-src;
      const char* fn="uniform vec4 swr_at;\nbool swr_atest(float a){ int f=int(swr_at.y); float r=swr_at.z;\n"
        "  if(f==0) return false; if(f==1) return a<r; if(f==2) return a==r; if(f==3) return a<=r; if(f==4) return a>r; if(f==5) return a!=r; if(f==6) return a>=r; return true; }\n";
      char* out=malloc(strlen(src)*2+strlen(fn)+64); memcpy(out,src,pre); out[pre]=0; strcat(out,fn); char* o=out+strlen(out); const char* q2=p;
      while(*q2){ if(!strncmp(q2,"return;",7)){ o+=sprintf(o,"{ if(swr_at.x!=0.0 && !swr_atest(frag_color0.w)) discard; return; }"); q2+=7; } else *o++=*q2++; }
      *o=0; free(src); src=out; } }
  /* Y flip */
  if(stage==ST_VS && src){ char* p=strstr(src,"void main(){"); if(p){ size_t pre=p-src; char* ns=malloc(strlen(src)+512);
      memcpy(ns,src,pre); ns[pre]=0; strcat(ns,"uniform vec4 swr_vp;\n"); strcat(ns,p); free(src); src=ns;
      /* patch every return */
      char* out=malloc(strlen(src)*3+64); char* o=out; const char* q2=src;
      while(*q2){ if(!strncmp(q2,"return;",7)){ o+=sprintf(o,"{ gl_Position.y *= swr_vp.x; if(swr_vp.y!=0.0) gl_Position.z = gl_Position.z*2.0 - gl_Position.w; return; }"); q2+=7; } else *o++=*q2++; }
      *o=0; free(src); src=out; } }
  return src; }

/* Vertex shaders drawn with instanced attributes (shader.h): the variant the draw needs, remembered in the shader cache
   (shader_cache/vs_instanced.bin) so the pre-build from GPU memory builds it too next time, before the first draw */
typedef struct { u64 h; u32 ai, as, iak; } IaHint;
static int g_pcache;
static IaHint g_iah[4096]; static int g_iah_n, g_iah_loaded;
static void ia_hints_load(void){ if(g_iah_loaded) return; g_iah_loaded=1;
  FILE* f=fopen("shader_cache/vs_instanced.bin","rb"); if(!f) return;
  IaHint e; while(g_iah_n<4096 && fread(&e,sizeof e,1,f)==1) if(e.iak) g_iah[g_iah_n++]=e;
  fclose(f); if(g_iah_n) LOG("shaders: %d instanced vertex shader variants known from earlier runs (built ahead)\n",g_iah_n); }
static void ia_hint_add(u64 h, u32 ai, u32 as, u32 iak){
  if(g_pcache<=0) return; ia_hints_load();
  for(int i=0;i<g_iah_n;i++) if(g_iah[i].h==h && g_iah[i].ai==ai && g_iah[i].as==as && g_iah[i].iak==iak) return;
  if(g_iah_n>=4096) return; IaHint e={h,ai,as,iak}; g_iah[g_iah_n++]=e;
  FILE* f=fopen("shader_cache/vs_instanced.bin","ab"); if(f){ fwrite(&e,sizeof e,1,f); fclose(f); } }
static u32 vs_key2(u32 ai, u32 as, u32 iak){ return ai^(as*31)^(iak? iak*0x85EBCA6Bu^0x1A000000u : 0u); }
static Sh* shader_get(u64 gva_code, int stage, u32 attr_int, u32 attr_sint){
  st_shaders++; g_sh_bind= stage==ST_VS? 0 : stage==ST_GS? 3 : 4; g_shader_cb_read=sh_cb_read; /* BRX table is only used to mark targets, length doesn't change */
  u32 key2= stage==ST_VS? vs_key2(attr_int,attr_sint,g_vs_iak) : (attr_int*0x9E3779B1u ^ attr_sint*0x85EBCA6Bu ^ g_fs_rtk);
  ShA* ca=&sha[(u32)((gva_code>>6)^(gva_code>>18)^((u64)key2*0x9E3779B1u)^((u32)stage<<11))&4095];
  if(ca->s && ca->gva==gva_code && ca->stage==stage && ca->key2==key2){
    if(ca->epoch==g_submit_epoch){ st_sh_fast++; return ca->s; }
    Sh* s=ca->s; u8* p=gmem_ptr(gva_code,s->clen); u64 q;
    if(p) q=fast_hash(p,s->clen,0); else { u8* t2=malloc(s->clen? s->clen : 1); gmem_read(gva_code,t2,s->clen); q=fast_hash(t2,s->clen,0); free(t2); }
    if(q==s->qh){ ca->epoch=g_submit_epoch; st_sh_fast++; return s; } }
  u8* code=gmem_ptr(gva_code,0x10000); u8* tmp=NULL;
  if(!code){ tmp=malloc(0x10000); gmem_read(gva_code,tmp,0x10000); code=tmp; }
  u64 hash_start=plat_ns();u32 len; u64 h=shader_hash(code,0x10000,&len);shader_hash_ns+=plat_ns()-hash_start;
  for(Sh* s=shh[h&1023];s;s=s->next) if(s->hash==h && s->stage==stage && s->key2==key2){
    ca->gva=gva_code; ca->key2=key2; ca->stage=stage; ca->epoch=g_submit_epoch; ca->s=s; free(tmp); return s; }
  Sh* s=calloc(1,sizeof *s); s->hash=h; s->stage=stage; s->key2=key2; s->ia_req= stage==ST_VS? g_vs_iak : 0; st_sh_new++;
  if(s->ia_req) ia_hint_add(h,attr_int,attr_sint,s->ia_req);
  s->clen=len; s->qh=fast_hash(code,len,0);
  ca->gva=gva_code; ca->key2=key2; ca->stage=stage; ca->epoch=g_submit_epoch; ca->s=s;
  if(stage==ST_FS){ s->si.tex_int_mask=attr_int; s->si.tex_sint_mask=attr_sint; s->si.rt_int_mask=g_fs_rtm; s->si.rt_sint_mask=g_fs_rts; }
  else { s->si.attr_int_mask=attr_int; s->si.attr_sint_mask=attr_sint; }
  u64 trans_start=plat_ns();u64 trans_key=translated_key(h,stage,key2,&s->si);Translated*cached=translated_get(trans_key);
  char*src=NULL;trans_ndep=0;trans_overflow=0;
  if(cached && cached->si.unsupported) cached=NULL;   /* translated before the translator could: try again */
  if(cached){s->si=cached->si;src=malloc(strlen(cached->src)+1);strcpy(src,cached->src);}
  else {g_shader_cb_read=trans_cb_read;g_vs_ia_req= stage==ST_VS? g_vs_iak : 0;src=shader_to_glsl(code,0x10000,stage,&s->si);g_vs_ia_req=0;g_shader_cb_read=sh_cb_read;}
  if(cached)shader_reuse_ns+=plat_ns()-trans_start;else shader_translate_ns+=plat_ns()-trans_start;
  /* dump shaders with indirect branches (code + cbufs) for offline analysis */
  { extern int g_opt_diag; if(g_opt_diag && src && strstr(src,"uint t_ = uint(")){ static int nb; if(nb<24){ nb++; plat_mkdir("captures"); plat_mkdir("captures/failed"); char fp[200];
      snprintf(fp,sizeof fp,"captures/failed/%016llx_%s.bin",(unsigned long long)h,stage==ST_VS?"vs":"fs"); FILE* f=fopen(fp,"wb"); if(f){ fwrite(code,1,0x10000,f); fclose(f); }
      sh_dump_cbs(h);
      u32* rr=g_last_r3d; if(rr){ snprintf(fp,sizeof fp,"captures/failed/%016llx_stages.txt",(unsigned long long)h); f=fopen(fp,"w");
        if(f){ for(int k=0;k<6;k++) fprintf(f,"slot %d: cfg=%08x offset=%08x\n",k,rr[0x800+k*0x10],rr[0x801+k*0x10]); fclose(f); } } } } }
  if(stage!=ST_FS) s->si.attr_sint_mask=attr_sint;
  if(s->si.unsupported) WARN("shader %016llx: %d untranslated instructions (first: %s)\n",(unsigned long long)h,s->si.unsupported,s->si.first_unsupported);
  if(s->si.unsupported && (strstr(s->si.first_unsupported,"untracked") || !strncmp(s->si.first_unsupported,"STG",3) || !strncmp(s->si.first_unsupported,"LDG",3))){ static int nd; if(nd<8){ nd++; char fp[200]; plat_mkdir("captures"); plat_mkdir("captures/failed");
      snprintf(fp,sizeof fp,"captures/failed/%016llx_%s.bin",(unsigned long long)h,stage==ST_VS?"vs":"fs"); aw_write(fp,code,0x10000,0);
      LOG("shader %016llx saved to %s (send it so the missing texture can be analyzed)\n",(unsigned long long)h,fp); } }
  if(!cached){src=sh_post(src,stage);if(stage==ST_FS)src=sh_nan_guard(src);translated_save(trans_key,&s->si,src);}
  if(stage==ST_FS) src=sh_dbg(src,h);
  GLenum ty= stage==ST_VS? GL_VERTEX_SHADER : stage==ST_FS? GL_FRAGMENT_SHADER : stage==ST_GS? GL_GEOMETRY_SHADER : stage==ST_CS? GL_COMPUTE_SHADER : stage==ST_TCS? GL_TESS_CONTROL_SHADER : GL_TESS_EVALUATION_SHADER;
  (void)ty; if(!src) s->failed=1;
  if(stage==ST_VS) src=dlg_vs_xfb(src);   /* DLAA: positions captured for motion vectors */
  s->src=src; src=NULL;   /* only compiled if it isn't in the disk cache */
  s->xfb= stage==ST_VS && s->src && strstr(s->src,"xfb_offset")!=NULL;
  { static const char* od=(const char*)1; if(od==(const char*)1) od=getenv("SWR_SHADER_OVERRIDE_DIR");   /* test only: <dir>/<hash>_vs.glsl replaces the translation */
    if(od && s->src){ char pth[512]; snprintf(pth,sizeof pth,"%s/%016llx_%s.glsl",od,(unsigned long long)h,stage==ST_VS?"vs":stage==ST_GS?"gs":"fs"); FILE* f=fopen(pth,"rb");
      if(f){ fseek(f,0,SEEK_END); long n=ftell(f); rewind(f); char* o=malloc((size_t)n+1); if(o && fread(o,1,(size_t)n,f)==(size_t)n){ o[n]=0; free(s->src); s->src=o; LOG("shaders: %016llx replaced by %s\n",(unsigned long long)h,pth); } else free(o); fclose(f); } } }
  { static int dump=-1; if(dump<0){ dump=getenv("SWR_DUMP_SHADERS")!=NULL; } if(dump && s->src){ char pth[256]; snprintf(pth,sizeof pth,"shader_%016llx_%d.glsl",(unsigned long long)h,stage); FILE* f=fopen(pth,"w"); if(f){ fputs(s->src,f); fclose(f);} } }
  free(src); free(tmp);
  s->next=shh[h&1023]; shh[h&1023]=s; return s; }

/* deferred compile + on-disk program binaries */
static int sh_ensure(Sh* s){
  if(s->gl) return 1; if(s->failed || !s->src) return 0;
  GLenum ty= s->stage==ST_VS? GL_VERTEX_SHADER : GL_FRAGMENT_SHADER; char err[4096]; err[0]=0;
  s->gl=compile(ty,s->src,err,sizeof err);
  if(!s->gl){ s->failed=1; WARN("shader %016llx (stage %d) failed to compile:\n%s\n",(unsigned long long)s->hash,s->stage,err); if(g_verbose>=2) WARN("---- GLSL ----\n%s\n",s->src); return 0; }
  return 1; }
static int g_pcache=-1; static char g_pc_tag[64];
static volatile u64 g_cmp_ns, g_cmp_n, g_cmp_max, g_bin_n, g_bin_ns;
static void aw_write(const char*,const void*,size_t,int);
typedef struct WarmStage { u64 key; GLuint program; GLint uloc; struct WarmStage* next; } WarmStage;
static WarmStage* warm_stages[512];static u32 warm_stage_count,warm_stage_used;
static void warm_stage_put(u64 key,GLuint program,GLint uloc){
  u32 h=(u32)(key^(key>>32))&511;WarmStage*w=malloc(sizeof *w);
  w->key=key;w->program=program;w->uloc=uloc;w->next=warm_stages[h];warm_stages[h]=w;warm_stage_count++;
}
static GLuint warm_stage_take(u64 key,GLint*uloc){
  u32 h=(u32)(key^(key>>32))&511;
  for(WarmStage*w=warm_stages[h];w;w=w->next)if(w->key==key&&w->program){GLuint p=w->program;*uloc=w->uloc;w->program=0;warm_stage_used++;return p;}
  return 0;
}
/* Shared by synchronous and background paths: metrics must count both. */
static GLuint binary_load(const char*path,int separable){
  u64 start=plat_ns();FILE*f=fopen(path,"rb");if(!f)return 0;
  u32 format=0,length=0;GLuint p=0;GLint ok=0;
  if(fread(&format,4,1,f)==1&&fread(&length,4,1,f)==1&&length&&length<(64u<<20)){
    void*bytes=malloc(length);
    if(bytes&&fread(bytes,1,length,f)==length){p=glCreateProgram();if(separable)p_glProgramParameteri(p,0x8258,GL_TRUE);
      p_glProgramBinary(p,format,bytes,(GLsizei)length);glGetProgramiv(p,GL_LINK_STATUS,&ok);if(!ok){glDeleteProgram(p);p=0;}}
    free(bytes);
  }fclose(f);
  if(ok){__atomic_add_fetch(&g_bin_n,1,__ATOMIC_RELAXED);__atomic_add_fetch(&g_bin_ns,plat_ns()-start,__ATOMIC_RELAXED);}
  else while(glGetError()!=GL_NO_ERROR){}
  return p;
}
/* Disk writes are owned by the writer thread, including program binaries. */
static void binary_save(GLuint p,u64 key,int separable){
  if(g_pcache<=0)return;GLint length=0;glGetProgramiv(p,GL_PROGRAM_BINARY_LENGTH,&length);if(length<=0)return;
  u8*bytes=malloc((size_t)length+8);if(!bytes)return;GLenum format=0;GLsizei got=0;
  p_glGetProgramBinary(p,length,&got,&format,bytes+8);
  if(got>0){u32 fm=format,n=(u32)got;memcpy(bytes,&fm,4);memcpy(bytes+4,&n,4);char path[160];
    snprintf(path,sizeof path,"shader_cache/%s_%s%016llx.bin",g_pc_tag,separable?"s":"",(unsigned long long)key);
    aw_write(path,bytes,(size_t)got+8,0);}
  free(bytes);
}



/* binary cache key is the GLSL text, so a new exe that emits the same source reuses old binaries */
static u64 src_key(Sh* s){ if(!s->skey){ u64 h= s->src? fast_hash((const u8*)s->src,strlen(s->src),0) : s->hash; s->skey=(h^((u64)(s->stage+1)<<58))|1; } return s->skey; }

static u64 prog_key(Sh* vs, Sh* fs){ return src_key(vs)*0x9E3779B97F4A7C15ull ^ src_key(fs)*0xC2B2AE3D27D4EB4Full ^ 0x5E9A0001ull; }

static u64 sh_key(Sh* s){ return src_key(s)*0x9E3779B97F4A7C15ull ^ 0x5E9A0000ull; }
static int g_par=-1;

static void pcache_init(void){
  if(g_pcache<0){ g_pcache= p_glProgramBinary && p_glGetProgramBinary && p_glProgramParameteri; if(g_pcache){ plat_mkdir("shader_cache");
      const char* rn=(const char*)glGetString(GL_RENDERER); const char* vv=(const char*)glGetString(GL_VERSION); u64 h=1469598103934665603ull;
      for(const char* q=rn;q&&*q;q++){ h^=(u8)*q; h*=1099511628211ull; } for(const char* q=vv;q&&*q;q++){ h^=(u8)*q; h*=1099511628211ull; }
      snprintf(g_pc_tag,sizeof g_pc_tag,"%08x",(u32)(h^(h>>32))); } } }
static void pack_add(u64 key, Sh* vs, Sh* fs);
static void pack_add_sh(u64 key, Sh* s);

static int sh_start(Sh* s){ if(s->gl) return 1; if(s->failed || !s->src) return 0;
  s->gl=glCreateShader(s->stage==ST_VS? GL_VERTEX_SHADER : GL_FRAGMENT_SHADER); const char* src=s->src; sh_source(s->gl,src); glCompileShader(s->gl); return 1; }
static GLuint prog_finish(Sh* vs, Sh* fs, GLuint p);
static u64 prog_key(Sh* vs, Sh* fs);
static int prog_cached(Sh* vs, Sh* fs);

static GLuint prog_build(Sh* vs, Sh* fs, int* pending){
  if(!vs || !fs || vs->failed || fs->failed) return 0;
  pcache_init();
  char path[160]; u64 key=prog_key(vs,fs);
  if(g_pcache){ snprintf(path,sizeof path,"shader_cache/%s_%016llx.bin",g_pc_tag,(unsigned long long)key);
    GLuint p=binary_load(path,0);if(p){pack_add(key,vs,fs);return p;} }
  if(g_par>0 && pending){ /* parallel compile: kick it off, poll on later draws */
    if(!sh_start(vs) || !sh_start(fs)) return 0;
    GLuint p=glCreateProgram(); glAttachShader(p,vs->gl); glAttachShader(p,fs->gl);
    if(g_pcache) p_glProgramParameteri(p,GL_PROGRAM_BINARY_RETRIEVABLE_HINT,GL_TRUE);
    glLinkProgram(p); *pending=1; return p; }
  if(!sh_ensure(vs) || !sh_ensure(fs)) return 0;
  GLuint p=glCreateProgram(); glAttachShader(p,vs->gl); glAttachShader(p,fs->gl);
  if(g_pcache) p_glProgramParameteri(p,GL_PROGRAM_BINARY_RETRIEVABLE_HINT,GL_TRUE);
  glLinkProgram(p); return prog_finish(vs,fs,p); }

static GLuint prog_finish(Sh* vs, Sh* fs, GLuint p){
  char path[160]; u64 key=prog_key(vs,fs); if(g_pcache) snprintf(path,sizeof path,"shader_cache/%s_%016llx.bin",g_pc_tag,(unsigned long long)key);
  GLint ok=0; glGetProgramiv(p,GL_LINK_STATUS,&ok);
  if(!ok){ Sh* ss[2]={vs,fs}; for(int k=0;k<2;k++){ GLint cok=1; glGetShaderiv(ss[k]->gl,GL_COMPILE_STATUS,&cok);
      if(!cok){ char e[4096]; glGetShaderInfoLog(ss[k]->gl,sizeof e,NULL,e); WARN("shader %016llx (stage %d) failed to compile:\n%s\n",(unsigned long long)ss[k]->hash,ss[k]->stage,e); ss[k]->failed=1; } } }
  if(!ok){ char log[2048]; glGetProgramInfoLog(p,2048,NULL,log); WARN("GL link: %s\n",log); glDeleteProgram(p);
    static int nd; if(nd<12 && vs->src && fs->src){ nd++; plat_mkdir("captures"); plat_mkdir("captures/failed"); char fp[200];
      snprintf(fp,sizeof fp,"captures/failed/%016llx_vs.glsl",(unsigned long long)vs->hash); FILE* f=fopen(fp,"w"); if(f){ fputs(vs->src,f); fclose(f); }
      snprintf(fp,sizeof fp,"captures/failed/%016llx_fs.glsl",(unsigned long long)fs->hash); f=fopen(fp,"w"); if(f){ fputs(fs->src,f); fclose(f); } }
    return 0; }
  pack_add(key,vs,fs);
  binary_save(p,key,0);
  return p; }

/* ============================================================ shader compile thread
   second shared context that compiles + links, so the GPU thread never blocks on the driver compiler.
   draws whose program isn't ready yet get skipped for a few frames */
static int prog_cached(Sh* vs, Sh* fs){ pcache_init(); if(g_pcache<=0) return 0; char path[160]; snprintf(path,sizeof path,"shader_cache/%s_%016llx.bin",g_pc_tag,(unsigned long long)prog_key(vs,fs)); FILE* f=fopen(path,"rb"); if(!f) return 0; fclose(f); return 1; }
typedef struct WJob { const char* vs; const char* fs; char* own_vs; char* own_fs; u64 key; volatile int state; volatile int run; GLuint prog; int keep; int sep; GLenum stype; char log[1536]; int try_bin; char bin_path[160]; } WJob;
#define WQN 8192
typedef struct { WJob* volatile e[WQN]; volatile u32 h, t; } WRing;
static WRing wq_hi, wq_lo; static volatile int g_worker;   /* 0 not started, 1 running, -1 unavailable */
static int wr_push(WRing* r, WJob* j){ u32 t=__atomic_load_n(&r->t,__ATOMIC_RELAXED), h=__atomic_load_n(&r->h,__ATOMIC_ACQUIRE); if(t-h>=WQN) return 0;
  r->e[t%WQN]=j; __atomic_store_n(&r->t,t+1,__ATOMIC_RELEASE); return 1; }

/* one producer (the GPU thread), any number of compile threads taking jobs */
static WJob* wr_pop(WRing* r){ for(;;){ u32 h=__atomic_load_n(&r->h,__ATOMIC_ACQUIRE), t=__atomic_load_n(&r->t,__ATOMIC_ACQUIRE); if(h==t) return NULL;
  WJob* j=r->e[h%WQN]; if(__atomic_compare_exchange_n(&r->h,&h,h+1,0,__ATOMIC_ACQ_REL,__ATOMIC_ACQUIRE)) return j; } }
extern int backend_gl_worker_current(void);

int g_gl_workers=1;   /* compile threads the backend made contexts for (backend_x11.c: [Performance] shader_threads) */
static volatile int g_workers_up, g_workers_done;
static void shader_worker(void* arg){ plat_diag_role("shader-worker");
  (void)arg; int ok=backend_gl_worker_current();
  if(ok) __atomic_add_fetch(&g_workers_up,1,__ATOMIC_ACQ_REL);
  __atomic_add_fetch(&g_workers_done,1,__ATOMIC_ACQ_REL);
  if(!ok){ if(__atomic_load_n(&g_workers_done,__ATOMIC_ACQUIRE)>=g_gl_workers && !__atomic_load_n(&g_workers_up,__ATOMIC_ACQUIRE)) __atomic_store_n(&g_worker,-1,__ATOMIC_RELEASE); return; }
  __atomic_store_n(&g_worker,1,__ATOMIC_RELEASE);
  { extern int g_opt_cmp_low; if(g_opt_cmp_low) plat_thread_low_priority(); }   /* only use the CPU the game isn't using */
  for(;;){
    WJob* j=wr_pop(&wq_hi); int lo=0; if(!j){ j=wr_pop(&wq_lo); lo=1; }
    if(!j){ plat_sleep_ns(1000000); continue; }
    { int z=0; if(!__atomic_compare_exchange_n(&j->run,&z,1,0,__ATOMIC_ACQ_REL,__ATOMIC_ACQUIRE)){ __atomic_store_n(&j->state,3,__ATOMIC_RELEASE); continue; } }   /* a draw took it */
    u64 tc0=plat_ns();
    if(j->try_bin){GLuint p=binary_load(j->bin_path,j->sep);if(p){glFinish();j->prog=p;__atomic_store_n(&j->state,1,__ATOMIC_RELEASE);continue;}}
    GLuint a=glCreateShader(j->sep? j->stype : GL_VERTEX_SHADER), b= j->sep? 0 : glCreateShader(GL_FRAGMENT_SHADER);
    const char* s1=j->vs; const char* s2=j->fs; sh_source(a,s1); glCompileShader(a); if(b){ sh_source(b,s2); glCompileShader(b); }
    GLuint p=glCreateProgram(); glAttachShader(p,a); if(b) glAttachShader(p,b);
    if(j->sep) p_glProgramParameteri(p,0x8258 /* GL_PROGRAM_SEPARABLE */,GL_TRUE);
    if(g_pcache>0) p_glProgramParameteri(p,GL_PROGRAM_BINARY_RETRIEVABLE_HINT,GL_TRUE);
    glLinkProgram(p); GLint ok=0; glGetProgramiv(p,GL_LINK_STATUS,&ok);
    if(!ok){ GLint c=1; char e[1024]; e[0]=0; glGetShaderiv(a,GL_COMPILE_STATUS,&c); if(!c){ glGetShaderInfoLog(a,sizeof e,NULL,e); snprintf(j->log,sizeof j->log,"%s: %s",j->sep? (j->stype==GL_VERTEX_SHADER? "VS" : "FS") : "VS",e); }
      else if(b && (glGetShaderiv(b,GL_COMPILE_STATUS,&c),!c)){ glGetShaderInfoLog(b,sizeof e,NULL,e); snprintf(j->log,sizeof j->log,"FS: %s",e); } else glGetProgramInfoLog(p,sizeof j->log,NULL,j->log);
      glDeleteProgram(p); p=0; }
    else binary_save(p,j->key,j->sep);
    glDeleteShader(a); if(b) glDeleteShader(b);   /* flagged for deletion, freed together with the program */
    if(p && !j->keep){ glDeleteProgram(p); p=0; }
    glFinish();
    { u64 dt=plat_ns()-tc0; __atomic_add_fetch(&g_cmp_ns,dt,__ATOMIC_RELAXED); __atomic_add_fetch(&g_cmp_n,1,__ATOMIC_RELAXED); if(dt>g_cmp_max) g_cmp_max=dt; }
    j->prog=p; __atomic_store_n(&j->state, ok? 1 : 2, __ATOMIC_RELEASE);
    if(lo) plat_sleep_ns(2000000);   /* background work yields to the game */
  } }

/* SWR_SYNC_SHADERS ([Launcher] wait_for_shaders=1, the default): a draw compiles its new shader and waits for it (no
   missing objects). The compile threads still start: they rebuild the shader pack (everything seen in earlier sessions
   that has no program binary for this driver yet) in the background, so later first uses load a binary instead of
   compiling. Before, this mode had no compile thread, and without GL_KHR_parallel_shader_compile (radeonsi) nothing
   was precompiled at all */
static int g_sync_draws;
typedef void (APIENTRY*PFN_UPS_)(GLuint,GLbitfield,GLuint); typedef void (APIENTRY*PFN_BPP_)(GLuint); typedef void (APIENTRY*PFN_GPP_)(GLsizei,GLuint*);
static PFN_UPS_ p_ups; static PFN_BPP_ p_bpp;
static const char* mp_why_unseen(u64 h, int stage); static int mp_claim(u64 key, Sh* s); static u64 g_mp_last_claim; static int mp_seen(u64 h, int stage); static u64 fb_get(u64 h, int stage, u32 key2); static u32 g_fb_used;
static void worker_start(void){
  g_sync_draws= getenv("SWR_SYNC_SHADERS")!=NULL;
  int started=0; for(int i=0;i<g_gl_workers;i++) if(!plat_thread(shader_worker,NULL,8u<<20)) started++;
  if(!started){ g_worker=-1; return; }
  u64 t0=plat_ns(); while(__atomic_load_n(&g_workers_done,__ATOMIC_ACQUIRE)<started && plat_ns()-t0<2000000000ull) plat_sleep_ns(1000000);
  if(g_worker!=1) g_worker=-1;
  if(g_worker==1) LOG("shaders: %d compiler thread%s active (%s)\n",g_workers_up,g_workers_up==1? "" : "s",
                      g_sync_draws? "draws wait for their new shaders; the threads precompile the shader pack" : "shaders compile in the background without freezing the game");
  else LOG("shaders: compiler thread not available (shaders compile on the GPU thread)\n"); }
/* ============================================================ separable programs
   one program per shader stage, compiled once; draws just bind the stages instead of linking every
   vs+fs combination */
static int g_sep=-1; static GLuint g_pipe; static int g_pipe_on; static GLuint g_pipe_vs, g_pipe_fs, g_pipe_gs;

#define ULOC_LAZY (-2)   /* swr_vp / swr_at found by the GL thread at the first set (glq_prog_uniform_named) */
static void prog_u4(GLuint p, GLint loc, int which, const float* v){ if(loc==ULOC_LAZY) glq_prog_uniform_named(p,which,v); else glProgramUniform4fv(p,loc,1,v); }
static void sh_uloc(Sh* s){u64 start=plat_ns(); s->uloc= s->sp? ULOC_LAZY : -1;shader_uniform_ns+=plat_ns()-start; }

/* Driver-parallel compile (async shader subsystem phase 2, ported from the sibling): a draw that reaches a shader
   the driver has not built yet starts the compile on the driver's threads and comes back (sps 4 below); completion
   is polled off the GL thread (pc_step, every 4th presented frame), so the GL thread never blocks in
   glGetProgramiv while the driver's compiler runs. A draw that must have its shader now (g_must_wait: table draws
   at level load, load-screen waits) drops the queued compile and builds it directly (sps 4 branch). Rate limit
   SWR_COMPILES_PER_FRAME (default 2) keeps a burst of new compiles from freezing the GL thread (NVIDIA parses
   each glCompileShader on it, 20-170 ms; a burst of dozens was a 1-1.5 s freeze). */
typedef struct { GLuint p; volatile int* flag; } PcEnt;
static Sh* g_pc[1024]; static int g_pc_n; static int g_must_wait;
static u32 g_par_built; static u64 g_par_max; static u32 g_cpf_frame, g_cpf_n;   /* draws' new compiles this frame */
typedef void (APIENTRY* PFN_GPIV_)(GLuint,GLenum,GLint*);
static void e_pcheck(void* a){   /* on the GL thread */
  static PFN_GPIV_ gp; if(!gp) gp=(PFN_GPIV_)backend_gl_proc("glGetProgramiv");
  int n=*(int*)a; PcEnt* e=(PcEnt*)((char*)a+16);
  for(int i=0;i<n;i++){ GLint d=0; gp(e[i].p,0x91B1 /* GL_COMPLETION_STATUS_KHR */,&d);
    if(d){ GLint ok=0; gp(e[i].p,GL_LINK_STATUS,&ok); __atomic_store_n(e[i].flag,ok? 1 : 2,__ATOMIC_RELEASE); } } }
static void pc_step(void){   /* GPU thread, every 4th frame: on NVIDIA the GL thread's glGetProgramiv waits while the
     driver's compile threads hold its compiler (the sibling measured e_pcheck at 224 ms on average, 49 times in a session) */
  if(g_frame&3) return;
  int n=0; for(int i=0;i<g_pc_n;i++) if(!__atomic_load_n(&g_pc[i]->pflag,__ATOMIC_ACQUIRE)) n++;
  if(!n) return;
  extern void* glq_alloc(size_t sz, size_t extra, void (*ex)(void*)); extern void glq_commit(void); extern int glq_active(void);
  size_t sz=16+(size_t)n*sizeof(PcEnt); char* a= glq_active()? (char*)glq_alloc(sz,0,e_pcheck) : (char*)malloc(sz);
  *(int*)a=n; PcEnt* e=(PcEnt*)(a+16); int k=0;
  for(int i=0;i<g_pc_n && k<n;i++) if(!__atomic_load_n(&g_pc[i]->pflag,__ATOMIC_ACQUIRE)){ e[k].p=g_pc[i]->pp; e[k].flag=&g_pc[i]->pflag; k++; }
  if(glq_active()) glq_commit(); else { e_pcheck(a); free(a); } }
static void pc_drop(Sh* s){ for(int i=0;i<g_pc_n;i++) if(g_pc[i]==s){ g_pc[i]=g_pc[--g_pc_n]; return; } }

static int sh_sep_ready(Sh* s){
  if(s->sps==2 || s->sps==3){ if(s->sj_up){ int st=__atomic_load_n(&s->sj_up->state,__ATOMIC_ACQUIRE);   /* drawn with the pre-built stand-in: swap in the real one once built */
      if(st){ struct WJob* j=s->sj_up; s->sj_up=NULL; if(st==1 && j->prog){ s->sp=j->prog; s->lu_ok=0; sh_uloc(s); pack_add_sh(j->key,s); } free(j); } }
    return 1; }
  if(s->sps==1){ int st=__atomic_load_n(&s->sj->state,__ATOMIC_ACQUIRE); if(!st) return 0;
    struct WJob* j=s->sj; s->sj=NULL;
    if(st==1){ s->sp=j->prog; s->sps=2; pack_add_sh(j->key,s); }
    else { s->sp=0; s->sps=3; WARN("shader %016llx (stage %d) failed to compile: %s\n",(unsigned long long)s->hash,s->stage,j->log);
      static int nd; if(nd<16 && s->src){ nd++; plat_mkdir("captures"); plat_mkdir("captures/failed"); char fp[200];
        snprintf(fp,sizeof fp,"captures/failed/%016llx_%s.glsl",(unsigned long long)s->hash,s->stage==ST_VS?"vs":"fs"); FILE* f=fopen(fp,"w"); if(f){ fputs(s->src,f); fclose(f); } } }
    free(j); sh_uloc(s); return 1; }
  if(s->sps==4){ /* the driver is compiling it (GL_KHR_parallel_shader_compile): drawn once it is done */
    int fl=__atomic_load_n(&s->pflag,__ATOMIC_ACQUIRE);
    if(!fl && (g_must_wait || s->pidx<0)){ GLint done=0; glGetProgramiv(s->pp,0x91B1 /* GL_COMPLETION_STATUS_KHR */,&done);   /* must have it now, or not in the list */
      if(done){ GLint ok=0; glGetProgramiv(s->pp,GL_LINK_STATUS,&ok); fl= ok? 1 : 2; } }
    if(!fl && g_must_wait){ /* still in the driver's queue but needed now: drop it and compile it directly (below) */
      if(s->pidx>=0) pc_drop(s); glDeleteProgram(s->pp); s->pp=0; s->sps=0; return sh_sep_ready(s); }
    if(!fl) return 0;
    if(s->pidx>=0) pc_drop(s);
    GLuint p=s->pp; s->pp=0;
    if(fl!=1){ char e[2048]; e[0]=0; glGetProgramInfoLog(p,sizeof e,NULL,e); WARN("shader %016llx (stage %d) failed to compile: %s\n",(unsigned long long)s->hash,s->stage,e); glDeleteProgram(p); s->sp=0; s->sps=3;
      static int nd; if(nd<16 && s->src){ nd++; plat_mkdir("captures"); plat_mkdir("captures/failed"); char fp[200];
        snprintf(fp,sizeof fp,"captures/failed/%016llx_%s.glsl",(unsigned long long)s->hash,s->stage==ST_VS?"vs":"fs"); FILE* f=fopen(fp,"w"); if(f){ fputs(s->src,f); fclose(f); } }
      return 1; }
    binary_save(p,s->pkey,1); s->sp=p; s->sps=2; sh_uloc(s); pack_add_sh(s->pkey,s);
    { u64 dt=plat_ns()-s->pt0; __atomic_add_fetch(&g_cmp_ns,dt,__ATOMIC_RELAXED); __atomic_add_fetch(&g_cmp_n,1,__ATOMIC_RELAXED); g_par_built++; if(dt>g_par_max) g_par_max=dt;
      /* slow driver builds (one took 24 s in the desert, its draws skipped all that time): which shader, how big, and its
         GLSL in captures/slow_shaders/ to see what makes the driver work so hard */
      if(dt>1000000000ull){ static int ns_; size_t len= s->src? strlen(s->src) : 0;
        LOG("shaders: %s %016llx took the driver %.1f s to build (%zu bytes of GLSL)\n",s->stage==ST_VS?"VS":s->stage==ST_GS?"GS":"FS",(unsigned long long)s->hash,dt/1e9,len);
        if(ns_<32 && s->src){ ns_++; plat_mkdir("captures"); plat_mkdir("captures/slow_shaders"); char fp[200];
          snprintf(fp,sizeof fp,"captures/slow_shaders/%016llx_%s.glsl",(unsigned long long)s->hash,s->stage==ST_VS?"vs":"fs");
          FILE* f=fopen(fp,"w"); if(f){ fputs(s->src,f); fclose(f); } } } }
    return 1; }
  s->sps=3; if(s->failed || !s->src) return 1;
  u64 key=sh_key(s); pcache_init();
  static int tsi=-1; if(tsi<0) tsi=getenv("SWR_TEST_STANDIN")!=NULL;   /* test only: every pre-built shader goes the stand-in way */
  if(!tsi){ {GLuint p=warm_stage_take(key,&s->uloc);if(p){s->sp=p;s->sps=2;return 1;}}
    int mpc=mp_claim(key,s); if(mpc>0){ s->sps=2; return 1; } if(mpc<0){ s->sps=0; return 0; } }

  if(g_worker==1 && !g_sync_draws){ /* disk binary or compile, both on the compile thread */
    struct WJob* j=calloc(1,sizeof *j); j->vs=s->src; j->key=key; j->keep=1; j->sep=1; j->stype= s->stage==ST_VS? GL_VERTEX_SHADER : s->stage==ST_GS? GL_GEOMETRY_SHADER : GL_FRAGMENT_SHADER;
    if(g_pcache>0){ j->try_bin=1; snprintf(j->bin_path,sizeof j->bin_path,"shader_cache/%s_s%016llx.bin",g_pc_tag,(unsigned long long)key); }
    if(wr_push(&wq_hi,j)){ s->sj=j; s->sps=1; return 0; }
    free(j); }
  if(g_pcache>0 && !tsi){char path[160];snprintf(path,sizeof path,"shader_cache/%s_s%016llx.bin",g_pc_tag,(unsigned long long)key);
    GLuint p=binary_load(path,1);if(p){s->sp=p;s->sps=2;sh_uloc(s);pack_add_sh(key,s);return 1;}}
  /* A shader with an indirect branch (BRX) takes its jump table from a constant buffer, which the pre-build doesn't have:
     it builds a version that can jump to any instruction instead, and the draw translates the real one with the table and
     compiled it right here, 50-160 ms each (seven in a row were an 850 ms freeze in a new area). That stand-in is just as
     correct, only bigger: draw with it now and compile the real one on a compile thread. SWR_NO_BRX_STANDIN=1: off */
  { static int off=-1; if(off<0) off=getenv("SWR_NO_BRX_STANDIN")!=NULL;
    if(!off && g_worker==1 && ((mp_seen(s->hash,s->stage)&2) || tsi)){ u64 fk=fb_get(s->hash,s->stage,s->key2); GLint ful=-1; GLuint fp= fk? warm_stage_take(fk,&ful) : 0;
      if(fp){ struct WJob* u=calloc(1,sizeof *u); u->vs=s->src; u->key=key; u->keep=1; u->sep=1; u->stype= s->stage==ST_VS? GL_VERTEX_SHADER : s->stage==ST_GS? GL_GEOMETRY_SHADER : GL_FRAGMENT_SHADER;
        if(wr_push(&wq_hi,u)){ s->sp=fp; s->sps=2; s->sj_up=u; sh_uloc(s); g_fb_used++;
          static int said; if(said<4){ said++; LOG("shaders: %016llx (indirect branch) drawn with the pre-built version while its own compiles\n",(unsigned long long)s->hash); } return 1; }
        free(u); warm_stage_put(fk,fp,ful); } } }
  struct WJob* j=calloc(1,sizeof *j); j->vs=s->src; j->key=key; j->keep=1; j->sep=1; j->stype= s->stage==ST_VS? GL_VERTEX_SHADER : s->stage==ST_GS? GL_GEOMETRY_SHADER : GL_FRAGMENT_SHADER;
  if(g_par>0 && !g_sync_draws && !g_must_wait){ /* at most g_cpf new ones a frame: NVIDIA parses each on the GL thread
       (glCompileShader 20-170 ms), and a burst of dozens at once was a 1-1.5 s freeze; the rest wait a frame or two.
       SWR_COMPILES_PER_FRAME=n, 0 = no limit */
    static int cpf=-1; if(cpf<0){ const char* e=getenv("SWR_COMPILES_PER_FRAME"); cpf= e? atoi(e) : 2; }
    if(g_cpf_frame!=g_frame){ g_cpf_frame=g_frame; g_cpf_n=0; }
    if(cpf>0 && g_cpf_n>=(u32)cpf){ free(j); s->sps=0; return 0; }   /* not started yet: sps 0 so the next frame starts it */
    g_cpf_n++;
  }
  if(g_par>0 && !g_sync_draws && !g_must_wait){ /* the driver compiles in parallel: start it and draw once it is done
       (sps 4 above) instead of waiting here or compiling inline, 100-500 ms each. A draw that must have its shader now
       (g_must_wait) skips both blocks and compiles inline right here. */
    GLuint a=glCreateShader(j->stype); const char* s1=s->src; sh_source(a,s1); glCompileShader(a);
    GLuint p=glCreateProgram(); glAttachShader(p,a); p_glProgramParameteri(p,0x8258,GL_TRUE); if(g_pcache>0) p_glProgramParameteri(p,GL_PROGRAM_BINARY_RETRIEVABLE_HINT,GL_TRUE);
    glLinkProgram(p); glDeleteShader(a);   /* flagged: freed together with the program */
    s->pp=p; s->pkey=key; s->pt0=plat_ns(); s->sps=4; s->pflag=0; s->pidx=-1; if(g_pc_n<1024){ g_pc[g_pc_n++]=s; s->pidx=1; }   /* pidx -1: list full, asked directly */
    free(j); return 0; }
  /* no compile thread, do it inline */
  u64 inline_start=plat_ns();
  GLuint a=glCreateShader(j->stype); const char* s1=s->src; sh_source(a,s1); glCompileShader(a);
  GLuint p=glCreateProgram(); glAttachShader(p,a); p_glProgramParameteri(p,0x8258,GL_TRUE); if(g_pcache>0) p_glProgramParameteri(p,GL_PROGRAM_BINARY_RETRIEVABLE_HINT,GL_TRUE);
  glLinkProgram(p); glDeleteShader(a); GLint ok=0; glGetProgramiv(p,GL_LINK_STATUS,&ok);
  if(!ok){ glGetProgramInfoLog(p,sizeof j->log,NULL,j->log); WARN("shader %016llx failed to compile: %s\n",(unsigned long long)s->hash,j->log); glDeleteProgram(p); p=0; }
  else binary_save(p,key,1);
  {u64 dt=plat_ns()-inline_start;__atomic_add_fetch(&g_cmp_ns,dt,__ATOMIC_RELAXED);__atomic_add_fetch(&g_cmp_n,1,__ATOMIC_RELAXED);if(dt>g_cmp_max)g_cmp_max=dt;
   if(dt>2000000) LOG("shaders: %s %016llx compiled at its first draw: %.1f ms (%s)\n",s->stage==ST_VS?"VS":s->stage==ST_GS?"GS":"FS",(unsigned long long)s->hash,dt/1e6,g_mp_last_claim==key? "the pre-build had it queued" : mp_seen(s->hash,s->stage)==0? mp_why_unseen(s->hash,s->stage) : (mp_seen(s->hash,s->stage)&2)? "pre-build translated it without constant values" : s->key2? "another variant than the pre-build's" : "pre-build made different GLSL");
   if(dt>2000000 && getenv("SWR_TRACE_FIRSTDRAW")) LOG("  key2 %08x seen %d tex_int %x rt_int %x\n",s->key2,mp_seen(s->hash,s->stage),s->si.tex_int_mask,s->si.rt_int_mask);}
  free(j); s->sp=p; s->sps= p? 2 : 3; sh_uloc(s); if(p) pack_add_sh(key,s); return 1; }

static void sep_init(void){
  g_sep=0; if(g_gles || getenv("SWR_NO_SEP") || !p_glProgramParameteri) goto out;
  p_ups=(PFN_UPS_)backend_gl_proc("glUseProgramStages"); p_bpp=(PFN_BPP_)backend_gl_proc("glBindProgramPipeline"); PFN_GPP_ gpp=(PFN_GPP_)backend_gl_proc("glGenProgramPipelines");
  if(!p_ups || !p_bpp || !gpp) goto out;
  gpp(1,&g_pipe); if(g_pipe) g_sep=1;
out: LOG("shaders: %s\n",g_sep? "one program per shader (each shader is compiled only once)" : "one program per combination"); }
typedef struct Prog { Sh* vs; Sh* fs; GLuint p; GLint vp_loc, at_loc; int pending; WJob* job; struct Prog* next; } Prog;
static Prog* progs[512];

static Prog* program_get(Sh* vs, Sh* fs){
  u32 k=(u32)((((size_t)vs)>>4)^(((size_t)fs)>>6))&511;
  for(Prog* p=progs[k];p;p=p->next) if(p->vs==vs && p->fs==fs) return p;
  Prog* p=calloc(1,sizeof *p); p->vs=vs; p->fs=fs;
  if(g_worker==1 && !g_sync_draws && vs && fs && !vs->failed && !fs->failed && vs->src && fs->src && !prog_cached(vs,fs)){
    WJob* j=calloc(1,sizeof *j); j->vs=vs->src; j->fs=fs->src; j->key=prog_key(vs,fs); j->keep=1;
    if(wr_push(&wq_hi,j)){ p->job=j; p->next=progs[k]; progs[k]=p; return p; } free(j); }
  p->p=prog_build(vs,fs,&p->pending);
  if(!p->pending){ p->vp_loc= p->p? ULOC_LAZY : -1; p->at_loc= p->p? ULOC_LAZY : -1; }
  p->next=progs[k]; progs[k]=p; return p; }

/* 1 = ready, 0 = driver still compiling (skip the draw) */
static int program_ready(Prog* p){
  if(p->job){ int s=__atomic_load_n(&p->job->state,__ATOMIC_ACQUIRE); if(!s) return 0;
    WJob* j=p->job; p->job=NULL;
    if(s==1){ p->p=j->prog; pack_add(j->key,p->vs,p->fs); p->vp_loc= p->p? ULOC_LAZY : -1; p->at_loc= p->p? ULOC_LAZY : -1; }
    else { p->p=0; WARN("GL link (thread): %s\n",j->log);
      static int nd; if(nd<12){ nd++; plat_mkdir("captures"); plat_mkdir("captures/failed"); char fp[200];
        snprintf(fp,sizeof fp,"captures/failed/%016llx_vs.glsl",(unsigned long long)p->vs->hash); FILE* f=fopen(fp,"w"); if(f){ fputs(p->vs->src,f); fclose(f); }
        snprintf(fp,sizeof fp,"captures/failed/%016llx_fs.glsl",(unsigned long long)p->fs->hash); f=fopen(fp,"w"); if(f){ fputs(p->fs->src,f); fclose(f); } } }
    free(j); return 1; }
  if(!p->pending) return 1;
  GLint done=0; glGetProgramiv(p->p,0x91B1 /* GL_COMPLETION_STATUS_KHR */,&done); if(!done) return 0;
  p->pending=0; p->p=prog_finish(p->vs,p->fs,p->p);
  p->vp_loc= p->p? ULOC_LAZY : -1; p->at_loc= p->p? ULOC_LAZY : -1; return 1; }

/* ============================================================ framebuffers */
static GLuint g_fbo, g_vao, g_vbuf[32], g_ibuf, g_ubuf[5][18], g_scratch_vao;
typedef struct { u64 cb[5][18]; u32 cbsize[5][18]; } CbState;
static CbState g_cb;

static void sh_dump_cbs(u64 h){ char fp[200]; FILE* f;
      for(int ci=0;ci<18;ci++){ u64 ca=g_cb.cb[g_sh_bind][ci]; if(!ca) continue; u32 csz=g_cb.cbsize[g_sh_bind][ci]; if(!csz||csz>0x10000) csz=0x10000;
        u8* cbb=malloc(csz); gmem_read(ca,cbb,csz); snprintf(fp,sizeof fp,"captures/failed/%016llx_cb%d.bin",(unsigned long long)h,ci); f=fopen(fp,"wb"); if(f){ fwrite(cbb,1,csz,f); fclose(f); } free(cbb); }
}

static int sh_cb_read(u32 idx, u32 off, u32* out){ if(idx>=18) return 0; u64 a=g_cb.cb[g_sh_bind][idx]; u32 sz=g_cb.cbsize[g_sh_bind][idx];
  if(!a || off+4>(sz? sz : 65536)) return 0; gmem_read(a+off,out,4); return 1; }
static Tex* g_rt[8]; static Tex* g_zt; static int g_nrt;

/* RT memory signature; if the CPU or DMA overwrote it something else lives there now */
static Tex* rt_texture(u64 gva, u32 w, u32 h, u32 fmt, u32 tile, int depth){
  GlFmt f= rt_format(fmt);
  u32 fkey=fmt|(depth? 0x10000 : 0);
  for(Tex* t=texh[hkey(gva)];t;t=t->next) if(t->gva==gva && t->is_rt && t->w==w && t->h==h && t->fkey==fkey){ t->last_used=g_frame; return t; }
  /* games reuse the same memory for RTs of different size/format within a frame (SMO does every frame).
     instead of destroying the old one, park it as an alias and reuse it when that size comes back.
     recreating meant a GL sync plus a deswizzle each time */
  Tex* rv=NULL;
  for(Tex* t=texh[hkey(gva)];t;t=t->next) if(t->gva==~0ull && t->alias==gva && t->is_rt && t->w==w && t->h==h && t->fkey==fkey && !rv) rv=t;
  for(Tex* t=texh[hkey(gva)];t;t=t->next) if(t->gva==gva && t->is_rt){ t->gva=~0ull; t->alias=gva; g_tmap_gen++; }
  static int noalias=-1; if(noalias<0) noalias=getenv("SWR_NO_RT_ALIAS")!=NULL;
  if(rv && !noalias){ rv->gva=gva; rv->alias=0; rv->last_used=g_frame; rv->hash=rt_sig(gva); rv->frame_checked=g_frame; return rv; }
  Tex* t=tex_create(gva,w,h,1,1,GL_TEXTURE_2D,f,fkey,!((tile>>12)&1),(tile>>4)&15,(tile>>8)&15,0,1);
  glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MIN_FILTER,GL_LINEAR); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MAG_FILTER,GL_LINEAR);
  /* seed from memory in case the CPU wrote it */
  if(!depth && !f.compressed && f.fmt==GL_RGBA && f.bpp==4){
    u64 sz=(u64)w*h*4; u8* lin=malloc(sz); u8* src=gmem_ptr(gva,sz*2);
    if(src && t->bl){ deswizzle(lin,w*4,src,w*4,h,t->bh); glBindTexture(GL_TEXTURE_2D,t->id); glTexSubImage2D(GL_TEXTURE_2D,0,0,0,w,h,GL_RGBA,GL_UNSIGNED_BYTE,lin); }
    free(lin); }
  t->hash=rt_sig(gva);
  return t; }

/* 3D RT (tile mode bit 16) or array (layers @0x206). drawn either in one pass with the VS picking the layer
   or slice by slice (base layer @0x208). backed by a 3D/array texture that 3D/array TICs at the same
   address then use directly (32^3 LUTs) */
static u64 st_rt_vol, st_waited; int g_draw_layered;
static int g_lf_light, g_lf_run, g_lf_reveal; static u64 g_lf_wait_ns;   /* load-screen detector (frame_stats) */
static u64 st_lf_waits, st_lf_wait_ns;   /* draws that waited for shaders on light frames, and how long */
static u64 st_dw_waits, st_dw_ns;   /* draws in play that waited for their shaders instead of being skipped */
static int getenv_cached_nolw(void){ static int v=-1; if(v<0) v=getenv("SWR_LOAD_WAIT")==NULL; return v; }

static Tex* rt_vol(Tex* t, u32 dep, int is3d){
  GLenum tg= is3d? GL_TEXTURE_3D : GL_TEXTURE_2D_ARRAY; Tex* v=t->vol; u32 sw=SC(t->w), sh=SC(t->h);
  if(v && (v->d!=dep || v->target!=tg || v->pitch!=sw || v->size!=sh)){ glDeleteTextures(1,&v->id); if(v->view) glDeleteTextures(1,&v->view); free(v); v=t->vol=NULL; g_fb_sig_ok=0; g_tmap_gen++; mb_reset(); }
  if(!v){ v=calloc(1,sizeof *v); v->gva=t->gva; v->w=t->w; v->h=t->h; v->d=dep; v->levels=1; v->target=tg; v->f=t->f; v->fkey=t->fkey; v->is_rt=1; v->gpu_written=1;
    v->bl=t->bl; v->bh=t->bh; v->pitch=sw; v->size=sh; v->swz[0]=GL_RED; v->swz[1]=GL_GREEN; v->swz[2]=GL_BLUE; v->swz[3]=GL_ALPHA;
    glGenTextures(1,&v->id); glBindTexture(tg,v->id); glTexStorage3D(tg,1,t->f.ifmt,sw,sh,dep);
    glTexParameteri(tg,GL_TEXTURE_MAX_LEVEL,0); glTexParameteri(tg,GL_TEXTURE_MIN_FILTER,GL_LINEAR); glTexParameteri(tg,GL_TEXTURE_MAG_FILTER,GL_LINEAR);
    t->vol=v; st_rt_vol++;
    static int said; if(said<8){ said++; LOG("gpu: %s render target %ux%ux%u at %llx (fmt %x)\n",is3d? "3D" : "array",t->w,t->h,dep,(unsigned long long)t->gva,t->fkey&0xFFFF); } }
  return v; }
/* current g_fbo attachments; skip reattaching if unchanged, every change makes the driver revalidate */
static GLuint g_fb_sig[10]; static int g_fb_lay[8]; static int g_fb_sig_ok; static u64 st_fb_skip; static int g_clear_layer=-1;

static void bind_framebuffer(GpuChannel* ch){
  u32* r=ch->r3d;
  u32 ctl=r[0x487]; u32 count=ctl&15; if(count>8) count=8;
  int n=0; g_nrt=0;
  glBindFramebuffer(GL_FRAMEBUFFER,g_fbo);
  GLuint sig[10]; int lay[8]; int anylay=0;
  for(u32 i=0;i<8;i++){
    Tex* t=NULL; lay[i]=-2;
    if(i<count){ u32 idx=(ctl>>(4+i*3))&7; u32* rt=&r[0x200+idx*0x10]; u64 a=((u64)rt[0]<<32)|rt[1];
      { static int dbg=-1; if(dbg<0) dbg=getenv("SWR_RTDBG")!=0; if(dbg) LOG("rtdbg %d: %llx %ux%u fmt=%x tile=%x arr=%x stride=%x base=%x\n",i,(unsigned long long)a,rt[2],rt[3],rt[4],rt[5],rt[6],rt[7],rt[8]); }
      if(a && rt[4] && rt[2] && rt[3]) t=rt_texture(a,rt[2],rt[3],rt[4],rt[5],0);
      u32 dep=rt[6]&0xFFFF; int is3d=(rt[5]>>16)&1;
      if(t && !t->f.depth && dep>1 && dep<=2048 && !getenv("SWR_NO_RTVOL")){ Tex* v=rt_vol(t,dep,is3d);
        if(v){ v->wgen++; v->last_used=g_frame;
          if(g_clear_layer>=0) lay[i]=(int)(rt[8]&0xFFFF)+g_clear_layer; else lay[i]= g_draw_layered? -1 : (int)(rt[8]&0xFFFF);
          if(lay[i]>=(int)dep) lay[i]=(int)dep-1; if(lay[i]==-1) anylay=1;
          g_rt[i]=t; sig[i]=v->id; n=i+1; t->gpu_written=1; t->wgen++; t->wtick=++g_wtick; v->wtick=t->wtick; continue; } } }
    g_rt[i]=t; sig[i]= t? t->id : 0;
    if(t){ n=i+1; t->gpu_written=1; t->wgen++; t->wtick=++g_wtick; }
  }
  g_nrt=n;
  g_zt=NULL;
  if(r[0x54E]){ u64 za=((u64)r[0x3F8]<<32)|r[0x3F9]; u32 zw=r[0x48A], zh=r[0x48B];
    /* the 2D engine's copy of a depth-stencil (dsa_copy) can come back as the depth target: Prime 4's Control Beam tests against
       such a copy of the scene's depth. A render target made for that address would be empty, and the whole beam failed its depth test */
    if(za && zw && zh){ Tex* da=dsa_find(za); g_zt= da && da->f.depth && da->w==zw && da->h==zh? da : rt_texture(za,zw,zh,r[0x3FA],r[0x3FB],1); } }
  if(anylay && g_zt){ g_zt=NULL; static int said; if(!said){ said=1; LOG("gpu: layered draw with depth: drawn without depth\n"); } }
  if(g_zt){ g_zt->wgen++; g_zt->wtick=++g_wtick; }
  GLenum att= g_zt? (g_zt->f.fmt==GL_DEPTH_STENCIL? GL_DEPTH_STENCIL_ATTACHMENT : GL_DEPTH_ATTACHMENT) : GL_DEPTH_STENCIL_ATTACHMENT;
  sig[8]= g_zt? g_zt->id : 0; sig[9]=att;
  if(g_fb_sig_ok && !memcmp(sig,g_fb_sig,sizeof sig) && !memcmp(lay,g_fb_lay,sizeof lay)){ st_fb_skip++; return; }
  g_tmap_gen++;
  GLenum bufs[8];
  for(u32 i=0;i<8;i++){ if(!g_fb_sig_ok || g_fb_sig[i]!=sig[i] || g_fb_lay[i]!=lay[i]){
      if(lay[i]==-2) glFramebufferTexture2D(GL_FRAMEBUFFER,GL_COLOR_ATTACHMENT0+i,GL_TEXTURE_2D,sig[i],0);
      else if(lay[i]==-1) glFramebufferTexture(GL_FRAMEBUFFER,GL_COLOR_ATTACHMENT0+i,sig[i],0);
      else glFramebufferTextureLayer(GL_FRAMEBUFFER,GL_COLOR_ATTACHMENT0+i,sig[i],0,lay[i]); }
    bufs[i]= sig[i]? GL_COLOR_ATTACHMENT0+i : GL_NONE; }
  memcpy(g_fb_lay,lay,sizeof lay);
  { static int dbg=-1; if(dbg<0) dbg=getenv("SWR_RTDBG")!=0; if(dbg){ GLenum st=glCheckFramebufferStatus(GL_FRAMEBUFFER); LOG("rtdbg fbo %x lay %d %d layered=%d err=%x\n",st,lay[0],lay[1],g_draw_layered,glGetError()); } }
  glDrawBuffers(8,bufs);
  if(!g_fb_sig_ok || g_fb_sig[8]!=sig[8] || g_fb_sig[9]!=sig[9]){
    glFramebufferTexture2D(GL_FRAMEBUFFER,GL_DEPTH_STENCIL_ATTACHMENT,GL_TEXTURE_2D,0,0);
    glFramebufferTexture2D(GL_FRAMEBUFFER,att,GL_TEXTURE_2D,sig[8],0); }
  memcpy(g_fb_sig,sig,sizeof sig); g_fb_sig_ok=1;
}

/* ============================================================ RT <-> memory, GPU 2D blits */
typedef struct { u32 format, linear, bh, depth, layer, pitch, width, height; u64 addr; } Surf2Dg;
static GLuint g_rfbo, g_dfbo;

static int rt_plain(Tex* t){ return t && !t->f.depth && !t->f.is_int && t->f.fmt==GL_RGBA && t->f.type==GL_UNSIGNED_BYTE && t->f.bpp==4; }
static void trace_note(const char* fmt, ...);
/* write RT contents back to guest memory for CPU-side DMA/2D */
static void state_dirty(void);

/* res scale != 1: GPU copy between the scaled RT and native size */
static GLuint rt_unscaled_copy(Tex* t, int to_real){
  GLuint tmp=0; glGenTextures(1,&tmp); glBindTexture(GL_TEXTURE_2D,tmp); glTexStorage2D(GL_TEXTURE_2D,1,t->f.ifmt,t->w,t->h);
  if(to_real){ glBindFramebuffer(GL_READ_FRAMEBUFFER,g_rfbo); glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,t->id,0); glReadBuffer(GL_COLOR_ATTACHMENT0);
    glBindFramebuffer(GL_DRAW_FRAMEBUFFER,g_dfbo); glFramebufferTexture2D(GL_DRAW_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,tmp,0); { GLenum b=GL_COLOR_ATTACHMENT0; glDrawBuffers(1,&b); }
    glDisable(GL_SCISSOR_TEST); glDisable(GL_FRAMEBUFFER_SRGB); glColorMaski(0,1,1,1,1); state_dirty();
    glBlitFramebuffer(0,0,(GLint)SC(t->w),(GLint)SC(t->h),0,0,(GLint)t->w,(GLint)t->h,GL_COLOR_BUFFER_BIT,GL_LINEAR); }
  return tmp; }

static void rt_scaled_put(Tex* t, GLuint tmp){
  glBindFramebuffer(GL_READ_FRAMEBUFFER,g_rfbo); glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,tmp,0); glReadBuffer(GL_COLOR_ATTACHMENT0);
  glBindFramebuffer(GL_DRAW_FRAMEBUFFER,g_dfbo); glFramebufferTexture2D(GL_DRAW_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,t->id,0); { GLenum b=GL_COLOR_ATTACHMENT0; glDrawBuffers(1,&b); }
  glDisable(GL_SCISSOR_TEST); glDisable(GL_FRAMEBUFFER_SRGB); glColorMaski(0,1,1,1,1); state_dirty();
  glBlitFramebuffer(0,0,(GLint)t->w,(GLint)t->h,0,0,(GLint)SC(t->w),(GLint)SC(t->h),GL_COLOR_BUFFER_BIT,GL_LINEAR);
  glBindFramebuffer(GL_FRAMEBUFFER,g_fbo); }

/* any uncompressed color RT (R16F heightmaps, RG16F flow maps...), games render these once and DMA them
   into the final texture */
static int rt_flushable(Tex* t){ return t && !t->f.depth && !t->f.compressed && t->f.bpp>0 && t->f.bpp<=16 && t->target==GL_TEXTURE_2D && !t->vol; }

static PFNGLMAPBUFFERRANGEPROC p_rbmap; static PFNGLUNMAPBUFFERPROC p_rbunmap; static PFNGLFENCESYNCPROC p_rbfs; static PFNGLCLIENTWAITSYNCPROC p_rbcws; static PFNGLDELETESYNCPROC p_rbds; static PFNGLBUFFERSTORAGEPROC p_rbbs;
static int rb_procs(void){ if(!p_rbmap){ p_rbmap=(PFNGLMAPBUFFERRANGEPROC)backend_gl_proc("glMapBufferRange"); p_rbunmap=(PFNGLUNMAPBUFFERPROC)backend_gl_proc("glUnmapBuffer");
    p_rbfs=(PFNGLFENCESYNCPROC)backend_gl_proc("glFenceSync"); p_rbcws=(PFNGLCLIENTWAITSYNCPROC)backend_gl_proc("glClientWaitSync"); p_rbds=(PFNGLDELETESYNCPROC)backend_gl_proc("glDeleteSync"); p_rbbs=(PFNGLBUFFERSTORAGEPROC)backend_gl_proc("glBufferStorage"); }
  return p_rbmap && p_rbunmap && p_rbfs && p_rbcws && p_rbds && p_rbbs; }
/* Occlusion queries (samples passed, report select 21). Prime 4 resets the counter (method 0x54C = 1), draws a test
   shape at the sun and reports how many of its pixels passed the depth test; that fades the lens flare. Every report
   used to read 1000, so the sun shone through trees and walls. A reset begins a GL samples-passed query, a report
   ends it and has the GPU copy the count into a mapped buffer; once the report's fence is done the sum since the
   reset goes to guest memory (a frame or two late, like a hardware readback the game polls). SWR_NO_OCCLUSION=1: off */
#define OQN 128
typedef struct { u64 addr; int shortf, ns; u8 slots[8]; GLsync fence; } OqRep;
static GLuint g_oq_buf; static volatile u64* g_oq_map; static int g_oq_ok=-1, g_oq_active=-1, g_oq_next, g_noqr, g_noqs; static u8 g_oqs[8]; static OqRep g_oqr[32];
static int rb_procs(void);
static int oq_init(void){
  if(g_oq_ok>=0) return g_oq_ok; g_oq_ok=0;
  if(getenv("SWR_NO_OCCLUSION") || g_gles || !rb_procs()) return 0;
  glGenBuffers(1,&g_oq_buf); glBindBuffer(0x9192,g_oq_buf);
  p_rbbs(0x9192,OQN*8,NULL,GL_MAP_READ_BIT|GL_MAP_PERSISTENT_BIT|GL_MAP_COHERENT_BIT);
  g_oq_map=(volatile u64*)p_rbmap(0x9192,0,OQN*8,GL_MAP_READ_BIT|GL_MAP_PERSISTENT_BIT|GL_MAP_COHERENT_BIT); glBindBuffer(0x9192,0);
  g_oq_ok= g_oq_map!=NULL; LOG("gpu: occlusion queries %s\n",g_oq_ok? "measured on the GPU (lens flares hide behind objects)" : "not available");
  return g_oq_ok; }
static void oq_begin(void){ int s=g_oq_next++%OQN; glq_occl(0,s,0,0); g_oq_active=s; }
void gpu_gl_oq_reset(void){
  if(!oq_init()) return;
  if(g_oq_active>=0) glq_occl(1,g_oq_active,0,0);
  g_noqs=0; oq_begin(); }
/* 1: the report is handled (written when the GPU has the count) */
int gpu_gl_oq_report(u64 addr, int shortf){
  if(!oq_init() || g_oq_active<0 || g_noqr>=32) return 0;
  glq_occl(1,g_oq_active,0,0); glq_occl(2,g_oq_active,g_oq_buf,(uintptr_t)g_oq_active*8);
  if(g_noqs<8) g_oqs[g_noqs++]=(u8)g_oq_active;
  OqRep* q=&g_oqr[g_noqr++]; q->addr=addr; q->shortf=shortf; q->ns=g_noqs; memcpy(q->slots,g_oqs,sizeof q->slots);
  q->fence=p_rbfs(GL_SYNC_GPU_COMMANDS_COMPLETE,0); { static int fl=-1; if(fl<0) fl=getenv("SWR_OQ_FLUSH")!=NULL; if(fl) glFlush(); }   /* no glFlush: one per report was a command-stream submit each, ~100 a frame;
     the frame's own flush at the swap sends it and the GL thread's fence poll sees it a frame later */
  oq_begin(); return 1; }
static void oq_poll(void){
  for(int i=0;i<g_noqr;){ OqRep* q=&g_oqr[i]; GLenum r=p_rbcws(q->fence,0,0);
    if(r!=GL_ALREADY_SIGNALED && r!=GL_CONDITION_SATISFIED){ i++; continue; }
    p_rbds(q->fence); u64 n=0; for(int k=0;k<q->ns;k++) n+=g_oq_map[q->slots[k]];
    if(g_scale!=1.0f) n=(u64)((double)n/((double)g_scale*g_scale));   /* drawn at the resolution scale: count native pixels */
    if(q->shortf) gmem_w32(q->addr,(u32)n); else { extern u64 gpu_ticks(void); u64 v[2]={n,gpu_ticks()}; gmem_write(q->addr,v,16); }
    { static u64 nr, nz, mx; nr++; if(n){ nz++; if(n>mx) mx=n; }
      if(nr<=4 || nr%600==0) LOG("gpu: occlusion report at %llx: %llu samples passed (%llu reports, %llu nonzero, most %llu)\n",(unsigned long long)q->addr,(unsigned long long)n,(unsigned long long)nr,(unsigned long long)nz,(unsigned long long)mx); }
    g_oqr[i]=g_oqr[--g_noqr]; } }

/* write a finished asynchronous readback into guest memory */
static void rt_rb_store(Tex* t, u64 gva, const u8* px){
  u32 w=t->rb_w, h=t->rb_h, bp=t->f.bpp;
  u64 sz= t->bl? bl_level_size(w,h,1,&t->f,t->bh,0,0,NULL) : (u64)w*h*bp; u8* dst=gmem_ptr(gva,sz);
  if(dst){ if(t->bl) swizzle(dst,px,w*bp,w*bp,h,t->bh); else memcpy(dst,px,(size_t)w*h*bp); }
  t->hash=rt_sig(gva); }
static int rt_rb_collect(Tex* t, u64 gva, int wait){
  if(!t->rb_fence || !rb_procs()) return 0;
  GLenum r=p_rbcws(t->rb_fence,wait? GL_SYNC_FLUSH_COMMANDS_BIT : 0,wait? 1000000000ull : 0);
  if(r!=GL_ALREADY_SIGNALED && r!=GL_CONDITION_SATISFIED) return 0;
  p_rbds(t->rb_fence); t->rb_fence=0;
  if(t->rb_ptr) rt_rb_store(t,gva,t->rb_ptr);   /* persistent coherent mapping: no GL call, so no wait for the GL thread */
  return 1; }

/* Small render targets read back for a copy (Prime 4's 16x1 auto-exposure every frame) are read asynchronously: a
   synchronous read waits for the whole frame queued so far, which turned into 50-300 ms hitches when the driver had
   work piled up. The copy gets the previous finished read (a frame or two old, which exposure doesn't notice).
   SWR_SYNC_READBACK=1 reads synchronously as before */
static int g_rb_read_only;   /* set by gpu_gl_rt_flush_read: the caller only reads the memory */
/* Targets that once qualified (read back 30 frames in a row) stay async, in this session and the next ones
   (readback_targets.txt next to the game): the streak restarts after every frame without a read (a load, a menu), and its
   30 synchronous reads, 11-15 ms each with a frame of work queued, were 200-300 ms of an area's load hitch every time */
static u64 g_rbs[64]; static int g_rbs_n=-1;
static u64 rbs_key(Tex* t, u64 gva){ return (gva^((u64)t->w<<40)^((u64)t->h<<52)^((u64)t->fkey*0x9E3779B97F4A7C15ull))|1; }
static int rbs_has(u64 k){
  if(g_rbs_n<0){ g_rbs_n=0; FILE* f=fopen("readback_targets.txt","r"); if(f){ char ln[64]; while(g_rbs_n<64 && fgets(ln,sizeof ln,f)){ u64 v=strtoull(ln,NULL,16); if(v) g_rbs[g_rbs_n++]=v; } fclose(f); } }
  for(int i=0;i<g_rbs_n;i++) if(g_rbs[i]==k) return 1; return 0; }
static void rbs_add(u64 k){ if(rbs_has(k) || g_rbs_n>=64) return; g_rbs[g_rbs_n++]=k; FILE* f=fopen("readback_targets.txt","a"); if(f){ fprintf(f,"%llx\n",(unsigned long long)k); fclose(f); } }
static int rt_flush_async(Tex* t, u64 gva){
  static int off=-1; if(off<0) off=getenv("SWR_SYNC_READBACK")!=NULL;
  /* only targets read back every frame (exposure) go async; one read on demand (a scan / picking check) must see
     this frame's contents: Prime 4's scan visor never found its target with a frame-old answer */
  if(t->rb_frame!=g_frame){ t->rb_streak= t->rb_frame+1==g_frame? t->rb_streak+1 : 0; t->rb_frame=g_frame; }
  if(off || !g_rb_read_only || !rb_procs() || (u64)t->w*t->h>4096 || g_gles) return 0;
  { u64 k=rbs_key(t,gva); if(t->rb_streak<30 && !t->rb_fence && !rbs_has(k)) return 0; if(t->rb_streak>=30) rbs_add(k); }
  u64 q0=plat_ns();
  if(t->rb_fence && !rt_rb_collect(t,gva,0)) return 1;
  u64 q1=plat_ns();   /* previous read still in flight: keep what memory has */
  u32 w=t->w, h=t->h, bp=t->f.bpp; GLsizeiptr n=(GLsizeiptr)w*h*bp;
  if(!t->rb_pbo || t->rb_w!=w || t->rb_h!=h){ if(t->rb_pbo){ glDeleteBuffers(1,&t->rb_pbo); t->rb_pbo=0; t->rb_ptr=NULL; }
    glGenBuffers(1,&t->rb_pbo); glBindBuffer(GL_PIXEL_PACK_BUFFER,t->rb_pbo);
    p_rbbs(GL_PIXEL_PACK_BUFFER,n,NULL,GL_MAP_READ_BIT|GL_MAP_PERSISTENT_BIT|GL_MAP_COHERENT_BIT);
    t->rb_ptr=(const u8*)p_rbmap(GL_PIXEL_PACK_BUFFER,0,n,GL_MAP_READ_BIT|GL_MAP_PERSISTENT_BIT|GL_MAP_COHERENT_BIT); t->rb_w=w; t->rb_h=h;
    if(!t->rb_ptr){ glBindBuffer(GL_PIXEL_PACK_BUFFER,0); glDeleteBuffers(1,&t->rb_pbo); t->rb_pbo=0; return 0; } }
  else glBindBuffer(GL_PIXEL_PACK_BUFFER,t->rb_pbo);
  u64 q2=plat_ns(); GLuint tmp= g_scale!=1.0f? rt_unscaled_copy(t,1) : 0; u64 q3=plat_ns();
  glBindFramebuffer(GL_READ_FRAMEBUFFER,g_rfbo); glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,tmp? tmp : t->id,0); glReadBuffer(GL_COLOR_ATTACHMENT0);
  glPixelStorei(GL_PACK_ALIGNMENT,1); glPixelStorei(GL_PACK_ROW_LENGTH,0);
  if(rt_plain(t)) glq_read_pixels_pbo(0,0,(GLsizei)w,(GLsizei)h,GL_RGBA,GL_UNSIGNED_BYTE,0);
  else { glBindTexture(GL_TEXTURE_2D,tmp? tmp : t->id); glq_get_tex_image_pbo(GL_TEXTURE_2D,0,t->f.fmt,t->f.type,0); }
  glBindBuffer(GL_PIXEL_PACK_BUFFER,0);
  glBindFramebuffer(GL_FRAMEBUFFER,g_fbo); if(tmp) glDeleteTextures(1,&tmp); state_dirty();
  u64 q4=plat_ns(); t->rb_fence=p_rbfs(GL_SYNC_GPU_COMMANDS_COMPLETE,0); glFlush(); u64 q5=plat_ns();
  if(q5-q0>10000000ull){ static int sd; if(sd<20){ sd++; LOG("rb: collect %.1f pbo %.1f copy %.1f read %.1f fence %.1f ms\n",(q1-q0)/1e6,(q2-q1)/1e6,(q3-q2)/1e6,(q4-q3)/1e6,(q5-q4)/1e6); } }
  static int said; if(!said){ said=1; LOG("gpu: small render target readbacks are asynchronous (%ux%u at %llx)\n",w,h,(unsigned long long)gva); }
  return 1; }

u32 g_dma_rect[5];   /* x bytes, y, width bytes (0 = no rectangle), lines, surface width bytes: set by dma_method */
/* A depth-stencil target a DMA copy reads: Prime 4's scan visor copies the depth-stencil around the reticle to memory
   (DMA block-linear -> linear, 120x100 pixels) and the CPU picks the target under the reticle from its stencil value.
   Only colour targets were written back, so the CPU read memory the GPU never filled, saw no target and the scan never
   started. Read back as the hardware lays it out: Z24S8 (0x14) depth<<8|stencil as GL packs it, S8Z24 (0x16) stencil
   in the top byte, ZF32_X24S8 8 bytes. SWR_NO_DEPTH_READBACK=1: off
   Reading the whole target took 8-12 ms a frame for those 120x100 pixels (MEASURED 2026-11-09, intro, 1280x720): only the
   part the copy reads comes back now. SWR_DEPTH_READBACK_WHOLE=1: the whole target again */
static void rt_flush_depth(Tex* t, u64 gva){
  static int off=-1; if(off<0) off=getenv("SWR_NO_DEPTH_READBACK")!=NULL; if(off || g_gles) return;
  u32 w=t->w, h=t->h, bp=t->f.bpp; if(t->f.fmt!=GL_DEPTH_STENCIL || (bp!=4 && bp!=8) || t->target!=GL_TEXTURE_2D || t->vol) return;
  static int whole=-1; if(whole<0) whole=getenv("SWR_DEPTH_READBACK_WHOLE")!=NULL;
  u32 rx=g_dma_rect[0]/bp, ry=g_dma_rect[1], rw=g_dma_rect[2]/bp, rh=g_dma_rect[3];
  int sub= !whole && t->bl && g_dma_rect[2] && g_dma_rect[4]==w*bp && !(g_dma_rect[0]%bp) && !(g_dma_rect[2]%bp) && rw && rh && rx+rw<=w && ry+rh<=h;
  u64 t0=plat_ns(); u8* px=malloc(sub? (size_t)rw*rh*bp : (size_t)w*h*bp); if(!px) return;
  GLuint tmp=0;
  /* scaled resolution, part of the target: read that part straight from the scaled depth-stencil and take the nearest
     pixel for each one the game reads. The scaled-down depth-stencil blit before the read took 600-770 ms a copy on
     NVIDIA (MEASURED 2026-11-09, resolution=2, scan visor: 1.5 FPS); the read alone is a few ms */
  if(sub && g_scale!=1.0f){
    u32 sw=SC(w), sh=SC(h), x0=(u32)(rx*g_scale), y0=(u32)(ry*g_scale), x1=SC(rx+rw), y1=SC(ry+rh);
    if(x1>sw) x1=sw; if(y1>sh) y1=sh; if(x0>=x1) x0= x1? x1-1 : 0; if(y0>=y1) y0= y1? y1-1 : 0;
    u32 bw=x1-x0, bh=y1-y0; u8* big=malloc((size_t)bw*bh*bp); if(!big){ free(px); return; }
    glPixelStorei(GL_PACK_ALIGNMENT,1); glPixelStorei(GL_PACK_ROW_LENGTH,0);
    glBindFramebuffer(GL_READ_FRAMEBUFFER,g_rfbo); glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,0,0);
    glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_DEPTH_STENCIL_ATTACHMENT,GL_TEXTURE_2D,t->id,0);
    glReadBuffer(GL_NONE); glReadPixels((GLint)x0,(GLint)y0,(GLsizei)bw,(GLsizei)bh,GL_DEPTH_STENCIL,t->f.type,big); glReadBuffer(GL_COLOR_ATTACHMENT0);
    glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_DEPTH_STENCIL_ATTACHMENT,GL_TEXTURE_2D,0,0);
    glBindFramebuffer(GL_FRAMEBUFFER,g_fbo); state_dirty();
    for(u32 y=0;y<rh;y++){ u32 sy=(u32)((ry+y+0.5f)*g_scale); sy= sy<y0? 0 : sy-y0; if(sy>=bh) sy=bh-1;
      for(u32 x=0;x<rw;x++){ u32 sx=(u32)((rx+x+0.5f)*g_scale); sx= sx<x0? 0 : sx-x0; if(sx>=bw) sx=bw-1;
        memcpy(px+((size_t)y*rw+x)*bp,big+((size_t)sy*bw+sx)*bp,bp); } }
    free(big);
  }
  else if(g_scale!=1.0f){ glGenTextures(1,&tmp); glBindTexture(GL_TEXTURE_2D,tmp); glTexStorage2D(GL_TEXTURE_2D,1,t->f.ifmt,w,h);
    glBindFramebuffer(GL_READ_FRAMEBUFFER,g_rfbo); glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,0,0);
    glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_DEPTH_STENCIL_ATTACHMENT,GL_TEXTURE_2D,t->id,0);
    glBindFramebuffer(GL_DRAW_FRAMEBUFFER,g_dfbo); glFramebufferTexture2D(GL_DRAW_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,0,0);
    glFramebufferTexture2D(GL_DRAW_FRAMEBUFFER,GL_DEPTH_STENCIL_ATTACHMENT,GL_TEXTURE_2D,tmp,0);
    glDisable(GL_SCISSOR_TEST); glDepthMask(GL_TRUE); glStencilMaskSeparate(GL_FRONT_AND_BACK,0xFF); state_dirty();
    glBlitFramebuffer(0,0,(GLint)SC(w),(GLint)SC(h),0,0,(GLint)w,(GLint)h,GL_DEPTH_BUFFER_BIT|GL_STENCIL_BUFFER_BIT,GL_NEAREST);
    glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_DEPTH_STENCIL_ATTACHMENT,GL_TEXTURE_2D,0,0); glFramebufferTexture2D(GL_DRAW_FRAMEBUFFER,GL_DEPTH_STENCIL_ATTACHMENT,GL_TEXTURE_2D,0,0); }
  glPixelStorei(GL_PACK_ALIGNMENT,1); glPixelStorei(GL_PACK_ROW_LENGTH,0);
  if(sub && g_scale!=1.0f){}   /* read above */
  else if(sub){ glBindFramebuffer(GL_READ_FRAMEBUFFER,g_rfbo); glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,0,0);
    glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_DEPTH_STENCIL_ATTACHMENT,GL_TEXTURE_2D,tmp? tmp : t->id,0);
    glReadBuffer(GL_NONE); glReadPixels((GLint)rx,(GLint)ry,(GLsizei)rw,(GLsizei)rh,GL_DEPTH_STENCIL,t->f.type,px); glReadBuffer(GL_COLOR_ATTACHMENT0);
    glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_DEPTH_STENCIL_ATTACHMENT,GL_TEXTURE_2D,0,0); }
  else { glBindTexture(GL_TEXTURE_2D,tmp? tmp : t->id); glGetTexImage(GL_TEXTURE_2D,0,GL_DEPTH_STENCIL,t->f.type,px); }
  glBindFramebuffer(GL_FRAMEBUFFER,g_fbo); if(tmp) glDeleteTextures(1,&tmp); state_dirty();
  if((t->fkey&0xFF)==0x16 && bp==4){ u32* q=(u32*)px; size_t np= sub? (size_t)rw*rh : (size_t)w*h; for(size_t i=0;i<np;i++) q[i]=(q[i]>>8)|(q[i]<<24); }
  u64 sz= t->bl? bl_level_size(w,h,1,&t->f,t->bh,0,0,NULL) : (u64)w*h*bp; u8* dst=gmem_ptr(gva,sz);
  if(dst){ if(sub){ for(u32 y=0;y<rh;y++) for(u32 x=0;x<rw;x++){ u64 o=bl_offset((rx+x)*bp,ry+y,0,w*bp,h,t->bh,0); if(o+bp<=sz) memcpy(dst+o,px+((size_t)y*rw+x)*bp,bp); } }
    else if(t->bl) swizzle(dst,px,w*bp,w*bp,h,t->bh); else memcpy(dst,px,(size_t)w*h*bp); }
  free(px); t->hash=rt_sig(gva);
  { static int nlog; u64 t1=plat_ns(); if(nlog<6 || (t1-t0)>8000000ull && nlog<30){ nlog++; LOG("gpu: depth-stencil %ux%u (format %x) at %llx copied to memory for a DMA copy (%s %ux%u, %.1f ms)\n",w,h,t->fkey&0xFF,(unsigned long long)gva,sub?"part,":"whole,",sub?rw:w,sub?rh:h,(t1-t0)/1e6); } }
  trace_note("  (depth-stencil %llx -> memory, %u bytes/px)\n",(unsigned long long)gva,bp); }

void gpu_gl_rt_flush(u64 gva){
  Tex* t=tex_find_rt(gva);
  if(t && t->f.depth && g_rb_read_only){ rt_flush_depth(t,gva); return; }
  if(!rt_flushable(t) || (g_gles && !rt_plain(t))) return;
  if(rt_flush_async(t,gva)) return;
  if(t->rb_fence) rt_rb_collect(t,gva,1);   /* an older async read must not land after this one */
  { static int nlog; if(nlog<40 && !rt_plain(t)){ nlog++; LOG("rt %llx %ux%u (fkey %x) copied to memory for a DMA/2D copy\n",(unsigned long long)gva,t->w,t->h,t->fkey); } }
  u32 w=t->w, h=t->h, bp=t->f.bpp; u8* px=malloc((size_t)w*h*bp); if(!px) return;
  GLuint tmp= g_scale!=1.0f? rt_unscaled_copy(t,1) : 0;
  glBindFramebuffer(GL_READ_FRAMEBUFFER,g_rfbo); glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,tmp? tmp : t->id,0); glReadBuffer(GL_COLOR_ATTACHMENT0);
  glPixelStorei(GL_PACK_ALIGNMENT,1); glPixelStorei(GL_PACK_ROW_LENGTH,0);
  if(rt_plain(t)) glReadPixels(0,0,(GLsizei)w,(GLsizei)h,GL_RGBA,GL_UNSIGNED_BYTE,px);
  else { glBindTexture(GL_TEXTURE_2D,tmp? tmp : t->id); glGetTexImage(GL_TEXTURE_2D,0,t->f.fmt,t->f.type,px); }
  glBindFramebuffer(GL_FRAMEBUFFER,g_fbo); if(tmp) glDeleteTextures(1,&tmp); state_dirty();
  u64 sz= t->bl? bl_level_size(w,h,1,&t->f,t->bh,0,0,NULL) : (u64)w*h*bp; u8* dst=gmem_ptr(gva,sz);
  if(dst){ if(t->bl) swizzle(dst,px,w*bp,w*bp,h,t->bh); else memcpy(dst,px,(size_t)w*h*bp); }
  free(px); t->hash=rt_sig(gva); trace_note("  (rt %llx -> memory, %u bytes/px)\n",(unsigned long long)gva,bp); }
void gpu_gl_rt_flush_read(u64 gva){ g_rb_read_only=1; gpu_gl_rt_flush(gva); g_rb_read_only=0; }

/* CPU copy changed the memory, reload the RT */
void gpu_gl_rt_reload(u64 gva){
  Tex* t=tex_find_rt(gva);
  /* DMA over an RT we can't reload (R8 video luma etc): drop the RT and read memory instead */
  if(t && !rt_plain(t)){ t->gva=~0ull; g_tmap_gen++; trace_note("  (new memory over rt %llx: rt discarded)\n",(unsigned long long)gva); return; }
  if(!rt_plain(t)) return;
  u32 w=t->w, h=t->h; u64 sz= t->bl? bl_level_size(w,h,1,&t->f,t->bh,0,0,NULL) : (u64)w*h*4; u8* src=gmem_ptr(gva,sz); if(!src) return;
  u8* lin=malloc((size_t)w*h*4); if(t->bl) deswizzle(lin,w*4,src,w*4,h,t->bh); else memcpy(lin,src,(size_t)w*h*4);
  GLuint tmp= g_scale!=1.0f? rt_unscaled_copy(t,0) : 0;
  glBindTexture(GL_TEXTURE_2D,tmp? tmp : t->id); glPixelStorei(GL_UNPACK_ALIGNMENT,1); glPixelStorei(GL_UNPACK_ROW_LENGTH,0); glTexSubImage2D(GL_TEXTURE_2D,0,0,0,w,h,GL_RGBA,GL_UNSIGNED_BYTE,lin);
  if(tmp){ rt_scaled_put(t,tmp); glDeleteTextures(1,&tmp); }
  free(lin); t->hash=rt_sig(gva); t->wgen++; trace_note("  (memory -> rt %llx)\n",(unsigned long long)gva); }
/* build 18 stopgap, authorized by RiRi 2026-12-13 ("if you cant properly kill the effect just force it back to
   half brightness immediately"): the scan-complete/save-prompt white veil is the frozen-scene snapshot composited
   too bright. The snapshot is a whole full-res RT->RT copy made at scan/save time (the veiled frame's composite
   samples it at draw #2 and outputs mean 209 from input mean 105; a normal frame contains no such copy at all:
   its trace has zero whole RT copies, and the veiled frame's only per-frame blits are partial-region UI copies).
   The exact color-space contract that breaks it is not pinned yet (double-sRGB-encode is the leading hypothesis,
   105->209 matches it arithmetically, but the freeze RT's storage format vs the composite's sample decode is
   unproven), so this halves the snapshot's stored bytes ONCE, at the copy, in storage space: monotonic in every
   color space downstream, so the composite lands near half brightness instead of white. Whole-copy gate keeps the
   UI's partial region copies and any DRS resample out; logged and capped so the next trigger audits what it hit.
   SWR_VEIL_DIM=0 disables, =<factor 0..1> overrides. */
static void state_dirty(void);
static int veil_stopgap(Tex* st, Tex* dt, int dx, int dy, int dw, int dh, double sx, double sy, double sdx, double sdy){
  static float fac=-1; static int said;
  if(fac<0){ const char* e=getenv("SWR_VEIL_DIM"); fac= e? (float)atof(e) : 0.5f; }
  if(fac<=0.f || fac>=1.f) return 0;
  if(dx||dy||dw!=(int)st->w||dh!=(int)st->h||sx||sy||sdx<st->w||sdy<st->h) return 0;   /* whole copy only */
  if(st->f.depth||dt->f.depth||st->target!=GL_TEXTURE_2D||dt->target!=GL_TEXTURE_2D) return 0;
  if(st->w<1200||st->h<600||dt->w<1200||dt->h<600) return 0;
  u32 sw=SC(st->w), sh=SC(st->h);
  u8* px=malloc((size_t)sw*sh*4); if(!px) return 0;
  glBindFramebuffer(GL_READ_FRAMEBUFFER,g_rfbo);
  glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,dt->id,0);
  glReadBuffer(GL_COLOR_ATTACHMENT0); glPixelStorei(GL_PACK_ALIGNMENT,1);
  glReadPixels(0,0,(GLint)sw,(GLint)sh,GL_RGBA,GL_UNSIGNED_BYTE,px);
  u32 rerr=glGetError();
  for(u64 k=0;k<(u64)sw*sh*4;k++) px[k]=(u8)((float)px[k]*fac+0.5f);
  glBindTexture(GL_TEXTURE_2D,dt->id); glPixelStorei(GL_UNPACK_ALIGNMENT,1);
  glTexSubImage2D(GL_TEXTURE_2D,0,0,0,(GLint)sw,(GLint)sh,GL_RGBA,GL_UNSIGNED_BYTE,px);
  glBindFramebuffer(GL_FRAMEBUFFER,g_fbo); state_dirty(); mb_reset();
  if(!rerr && said<4){ said++; LOG("gpu: veil stopgap: dimmed a whole full-res RT copy into %llx at frame %u by x%g (SWR_VEIL_DIM: 0 disables)\n",(unsigned long long)dt->gva,g_frame,(double)fac); }
  free(px);
  return 0; }

/* 2D blit from an RT, done on the GPU */
static void state_dirty(void);

int r3d_blit_gl(Surf2Dg* s, Surf2Dg* d, int dx, int dy, int dw, int dh, double sx, double sy, double sdx, double sdy){ state_dirty();
  Tex* st=tex_find_rt(s->addr);
  trace_note("BLIT2D %llx(%ux%u f%x%s) -> %llx(%ux%u f%x) dst(%d,%d %dx%d) src(%.1f,%.1f step %.3f,%.3f)\n",(unsigned long long)s->addr,s->width,s->height,s->format,st?" RT":"",
    (unsigned long long)d->addr,d->width,d->height,d->format,dx,dy,dw,dh,sx,sy,sdx,sdy);
  if(st && !st->f.depth){ for(Tex* q=texh[hkey(s->addr)];q;q=q->next) if(q->gva==s->addr && q->is_rt && q->f.depth && q!=st){ static int said; if(said<4){ said++; LOG("gpu: 2D copy source %llx: colour RT %ux%u (fmt %x) picked, a depth RT %ux%u is there too\n",(unsigned long long)s->addr,st->w,st->h,st->f.ifmt,q->w,q->h); } } }
  if(st && st->f.depth){   /* depth-stencil to a colour surface (a G24R8 view for shaders): copied on the GPU, see dsa_copy */
    int ok= st->f.fmt==GL_DEPTH_STENCIL && dx==0 && dy==0 && dw>0 && dh>0 && (u32)dw<=st->w && (u32)dh<=st->h && sx<1.0 && sy<1.0 && fabs(sdx-1.0)<1e-6 && fabs(sdy-1.0)<1e-6;
    if(ok) return dsa_copy(st,d->addr,(u32)dw,(u32)dh);
    static int said; if(said<8){ said++; LOG("gpu: 2D copy from depth %ux%u (fmt %x) at %llx not handled: dst %d,%d %dx%d src %.2f,%.2f step %.3f,%.3f\n",st->w,st->h,st->f.ifmt,(unsigned long long)st->gva,dx,dy,dw,dh,sx,sy,sdx,sdy); }
    return 0; }
  if(!st || st->f.depth) return 0;
  u32 tile=(d->linear? 0x1000u : 0)|(d->bh<<4);
  Tex* dt=rt_texture(d->addr,d->width,d->height,d->format,tile,0); if(!dt || dt==st || dt->f.depth) return 0;
  if(st->f.is_int!=dt->f.is_int) return 0;
  glBindFramebuffer(GL_READ_FRAMEBUFFER,g_rfbo); glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,st->id,0); glReadBuffer(GL_COLOR_ATTACHMENT0);
  glBindFramebuffer(GL_DRAW_FRAMEBUFFER,g_dfbo); glFramebufferTexture2D(GL_DRAW_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,dt->id,0); { GLenum b=GL_COLOR_ATTACHMENT0; glDrawBuffers(1,&b); }
  glDisable(GL_SCISSOR_TEST); glDisable(GL_FRAMEBUFFER_SRGB); glColorMaski(0,1,1,1,1);
  float S=g_scale; int scaled= sdx!=1.0 || sdy!=1.0 || S!=1.0f;
  glBlitFramebuffer((GLint)(sx*S),(GLint)(sy*S),(GLint)((sx+sdx*dw)*S),(GLint)((sy+sdy*dh)*S),(GLint)(dx*S),(GLint)(dy*S),(GLint)((dx+dw)*S),(GLint)((dy+dh)*S),GL_COLOR_BUFFER_BIT,(scaled && !st->f.is_int)? GL_LINEAR : GL_NEAREST);
  veil_stopgap(st,dt,dx,dy,dw,dh,sx,sy,sdx,sdy);
  glBindFramebuffer(GL_FRAMEBUFFER,g_fbo); dt->last_used=g_frame; dt->wgen++; dt->wtick=++g_wtick;
  return 1; }

/* ============================================================ fixed state */
static GLenum blend_factor(u32 v){
  if(v&0x4000) return v&~0x4000u;
  switch(v){ case 1: return GL_ZERO; case 2: return GL_ONE; case 3: return GL_SRC_COLOR; case 4: return GL_ONE_MINUS_SRC_COLOR; case 5: return GL_SRC_ALPHA; case 6: return GL_ONE_MINUS_SRC_ALPHA;
    case 7: return GL_DST_ALPHA; case 8: return GL_ONE_MINUS_DST_ALPHA; case 9: return GL_DST_COLOR; case 10: return GL_ONE_MINUS_DST_COLOR; case 11: return GL_SRC_ALPHA_SATURATE;
    case 14: return GL_CONSTANT_COLOR; case 15: return GL_ONE_MINUS_CONSTANT_COLOR; case 16: return GL_SRC1_COLOR; case 17: return GL_ONE_MINUS_SRC1_COLOR; case 18: return GL_SRC1_ALPHA; case 19: return GL_ONE_MINUS_SRC1_ALPHA; }
  return GL_ONE; }

static GLenum blend_eq(u32 v){ if(v>=0x8000) return v; switch(v){ case 1: return GL_FUNC_ADD; case 2: return GL_FUNC_SUBTRACT; case 3: return GL_FUNC_REVERSE_SUBTRACT; case 4: return GL_MIN; case 5: return GL_MAX; } return GL_FUNC_ADD; }

static GLenum cmp_func(u32 v){ if(v>=0x200 && v<=0x207) return v; if(v>=1 && v<=8) return GL_NEVER+(v-1); return GL_ALWAYS; }

static GLenum stencil_op(u32 v){ switch(v){ case 1: return GL_KEEP; case 2: return GL_ZERO; case 3: return GL_REPLACE; case 4: return GL_INCR; case 5: return GL_DECR; case 6: return GL_INVERT; case 7: return GL_INCR_WRAP; case 8: return GL_DECR_WRAP; case 0: return GL_ZERO; } return v; }

/* fixed-state signature: unchanged regs since the last draw -> skip ~70 GL calls
   (each call costs on Intel's driver and we do ~1000 draws a frame) */
static int g_state_ok; static u32 g_state_sig[256]; static u64 st_state_skip;
/* native 0..1 depth (GL 4.5 clip control). remapping z*2-w in the shader loses precision far away */
static PFNGLCLIPCONTROLPROC p_clip; static int g_clip_mode=-1;
static float g_dl_jx, g_dl_jy;              /* DLAA: this draw's sub-pixel jitter (0 unless a jittered scene draw) */
static float g_dl_vp[4], g_dl_dr[2], g_dl_po[3];   /* the draw's unjittered viewport, depth range, polygon offset (for the replay) */
static int g_gs_ok;

static void state_dirty(void){ g_state_ok=0; g_gs_ok=0; }
void gpu_gl_state_dirty(void){ state_dirty(); }   /* the in-game menu drew with its own GL state (beyond_ui/ov.cpp) */
/* FPS counter (main.c fps_overlay_rects) onto the window's framebuffer, as scissored clears */
void gpu_gl_fps_overlay(void){
  extern int fps_overlay_rects(int,int,int(*)[5],int); int (*r)[5]; int buf[96][5]; r=buf; int w=1,h=1; backend_window_size(&w,&h);
  int n=fps_overlay_rects(w,h,r,96); if(!n) return;
  glBindFramebuffer(GL_DRAW_FRAMEBUFFER,0); glEnable(GL_SCISSOR_TEST); glColorMask(GL_TRUE,GL_TRUE,GL_TRUE,GL_TRUE);
  for(int i=0;i<n;i++){ glScissor(r[i][0],h-r[i][1]-r[i][3],r[i][2],r[i][3]);
    if(r[i][4]) glClearColor(1.0f,0.92f,0.2f,1.0f); else glClearColor(0.0f,0.0f,0.0f,1.0f);
    glClear(GL_COLOR_BUFFER_BIT); }
  glDisable(GL_SCISSOR_TEST); state_dirty(); }

/* the native Vulkan renderer's prompt overlay (snxvk hdr.c) asks for a picture here: there is none for this game */
int skip_prompt_rgba(u8** px, int* w, int* h, int* tw){ (void)px; (void)w; (void)h; (void)tw; return 0; }

static void apply_state(GpuChannel* ch){
  u32* r=ch->r3d;
  { u32 sig[256]; int n=0;
#define SR(a,b) for(u32 q_=(a);q_<=(b);q_++) sig[n++]=r[q_];
    SR(0x280,0x285) SR(0x300,0x303) SR(0x35F,0x35F) SR(0x36B,0x36B) SR(0x372,0x372) SR(0x380,0x382) SR(0x3D5,0x3D7) SR(0x3E4,0x3E4)
    SR(0x4B3,0x4B3) SR(0x4B8,0x4BA) SR(0x4C3,0x4C3) SR(0x4C7,0x4CA) SR(0x4D0,0x4DF) SR(0x4E0,0x4E7) SR(0x4ED,0x4ED) SR(0x546,0x546)
    SR(0x55B,0x55B) SR(0x565,0x569) SR(0x56F,0x56F) SR(0x591,0x592) SR(0x646,0x648) SR(0x680,0x687) SR(0x780,0x7BF)
#undef SR
    sig[n++]= g_zt? 1u : 0u; memcpy(&sig[n++],&g_scale,4); memcpy(&sig[n++],&g_dl_jx,4); memcpy(&sig[n++],&g_dl_jy,4);
    if(g_state_ok && !memcmp(sig,g_state_sig,(size_t)n*4)){ st_state_skip++; return; }
    memcpy(g_state_sig,sig,(size_t)n*4); g_state_ok=1; }
  if(p_clip){ int m=r[0x35F]&1; if(m!=g_clip_mode){ p_clip(0x8CA1 /* LOWER_LEFT */, m? 0x935F /* ZERO_TO_ONE */ : 0x935E /* NEGATIVE_ONE_TO_ONE */); g_clip_mode=m; } }
  /* grouped so only what changed hits GL */
  static u32 gs[16][20]; int ok=g_gs_ok; g_gs_ok=1;
#define GRP(id_, ...) u32 k_##id_[]={__VA_ARGS__}; if(!ok || memcmp(gs[id_],k_##id_,sizeof k_##id_)) if(memcpy(gs[id_],k_##id_,sizeof k_##id_))
  u32 gsc; memcpy(&gsc,&g_scale,4);
  float vt[6]; memcpy(vt,&r[0x280],24);
  float sx=vt[0], sy=vt[1], tx=vt[3], ty=vt[4];
  u32 gjx, gjy; memcpy(&gjx,&g_dl_jx,4); memcpy(&gjy,&g_dl_jy,4);
  { GRP(0, r[0x280],r[0x281],r[0x282],r[0x283],r[0x284],r[0x285],r[0x35F],r[0x300],r[0x301],r[0x302],r[0x303],r[0x380],r[0x381],r[0x382],gsc,gjx,gjy){
    float x0=tx-fabsf_(sx), y0=ty-fabsf_(sy), w=2*fabsf_(sx), h=2*fabsf_(sy);
    if(w<1||h<1){ u32 vx=r[0x300], vy=r[0x301]; x0=(float)(vx&0xFFFF); w=(float)(vx>>16); y0=(float)(vy&0xFFFF); h=(float)(vy>>16); }
    glViewportIndexedf(0,x0*g_scale+g_dl_jx,y0*g_scale+g_dl_jy,w*g_scale,h*g_scale);
    g_dl_vp[0]=x0*g_scale; g_dl_vp[1]=y0*g_scale; g_dl_vp[2]=w*g_scale; g_dl_vp[3]=h*g_scale;
    float n, f; memcpy(&n,&r[0x302],4); memcpy(&f,&r[0x303],4);
    /* depth goes through the viewport transform (z*scale_z+translate_z) like on hw / yuzu's vk backend.
       SMO's fog pass draws at z=1 with NOTEQUAL to skip the sky, so this has to be exact */
    if((vt[2]!=0.0f || vt[5]!=0.0f) && !getenv_cached_depthregs()){ float red= (r[0x35F]&1)? 0.0f : 1.0f; n=vt[5]-vt[2]*red; f=vt[5]+vt[2];
      if(fabsf_(n)<1e-6f) n=0.0f; if(fabsf_(n-1.0f)<1e-6f) n=1.0f; if(fabsf_(f)<1e-6f) f=0.0f; if(fabsf_(f-1.0f)<1e-6f) f=1.0f; }
    glDepthRangeIndexed(0,n,f); g_dl_dr[0]=n; g_dl_dr[1]=f;
    if(r[0x380]&1){ u32 xs=r[0x381], ys=r[0x382]; glEnable(GL_SCISSOR_TEST); glScissorIndexed(0,(GLint)((xs&0xFFFF)*g_scale),(GLint)((ys&0xFFFF)*g_scale),(GLsizei)(((xs>>16)-(xs&0xFFFF))*g_scale+0.5f),(GLsizei)(((ys>>16)-(ys&0xFFFF))*g_scale+0.5f)); }
    else glDisable(GL_SCISSOR_TEST); } }
  /* raster state (winding flips with the Y flip) */
  { float w=2*fabsf_(sx), h=2*fabsf_(sy); int yflip= (w<1||h<1)? 0 : (sy<0);
    GRP(1, r[0x646],r[0x647],r[0x648],r[0x36B],r[0x372],r[0x55B],r[0x56F],(u32)yflip){
    if(r[0x646]){ glEnable(GL_CULL_FACE); glCullFace(r[0x648]==0x404? GL_FRONT : r[0x648]==0x408? GL_FRONT_AND_BACK : GL_BACK); } else glDisable(GL_CULL_FACE);
    { GLenum ff= r[0x647]==0x900? GL_CW : GL_CCW; if(yflip) ff= ff==GL_CW? GL_CCW : GL_CW; glFrontFace(ff); }
    glPolygonMode(GL_FRONT_AND_BACK, r[0x36B]==0x1B01? GL_LINE : r[0x36B]==0x1B00? GL_POINT : GL_FILL);
    if(r[0x372]){ float fac, un; memcpy(&fac,&r[0x55B],4); memcpy(&un,&r[0x56F],4); glEnable(GL_POLYGON_OFFSET_FILL); glPolygonOffset(fac,un); g_dl_po[0]=1; g_dl_po[1]=fac; g_dl_po[2]=un; } else { glDisable(GL_POLYGON_OFFSET_FILL); g_dl_po[0]=0; } } }
  /* depth / stencil */
  { u32 z= g_zt? 1u : 0u;
    GRP(2, z,r[0x4B3],r[0x4C3],r[0x4BA],r[0x4E0],r[0x4E1],r[0x4E2],r[0x4E3],r[0x4E4],r[0x4E5],r[0x4E6],r[0x4E7],r[0x565],r[0x566],r[0x567],r[0x568],r[0x569],r[0x3D5],r[0x3D6],r[0x3D7]){
    if(r[0x4B3] && g_zt){ glEnable(GL_DEPTH_TEST); glDepthFunc(cmp_func(r[0x4C3])); } else glDisable(GL_DEPTH_TEST);
    glDepthMask(r[0x4BA] && g_zt? GL_TRUE : GL_FALSE);
    if(r[0x4E0] && g_zt){ glEnable(GL_STENCIL_TEST);
      glStencilFuncSeparate(GL_FRONT,cmp_func(r[0x4E4]),r[0x4E5],r[0x4E6]); glStencilOpSeparate(GL_FRONT,stencil_op(r[0x4E1]),stencil_op(r[0x4E2]),stencil_op(r[0x4E3])); glStencilMaskSeparate(GL_FRONT,r[0x4E7]);
      if(r[0x565]){ glStencilFuncSeparate(GL_BACK,cmp_func(r[0x569]),r[0x3D5],r[0x3D7]); glStencilOpSeparate(GL_BACK,stencil_op(r[0x566]),stencil_op(r[0x567]),stencil_op(r[0x568])); glStencilMaskSeparate(GL_BACK,r[0x3D6]); }
      else { glStencilFuncSeparate(GL_BACK,cmp_func(r[0x4E4]),r[0x4E5],r[0x4E6]); glStencilOpSeparate(GL_BACK,stencil_op(r[0x4E1]),stencil_op(r[0x4E2]),stencil_op(r[0x4E3])); glStencilMaskSeparate(GL_BACK,r[0x4E7]); } }
    else glDisable(GL_STENCIL_TEST); } }
  /* blend + color masks */
  { GRP(3, r[0x4B8]&1,r[0x4C7],r[0x4C8],r[0x4C9],r[0x4CA]){
    if(r[0x4B8]&1) glEnable(GL_FRAMEBUFFER_SRGB); else glDisable(GL_FRAMEBUFFER_SRGB);   /* framebuffer_srgb */
    float bc[4]; memcpy(bc,&r[0x4C7],16); glBlendColor(bc[0],bc[1],bc[2],bc[3]); } }
  for(int i=0;i<8;i++){
    u32 cm= r[0x3E4]? r[0x680] : r[0x680+i]; int en= r[0x4D8+i]; u32* b=&r[0x780+i*8];
    u32 k[12]={cm&0xFFFF,(u32)en,0,0,0,0,0,0,0,0,0,0};
    if(en){ k[2]=r[0x4B9]; if(r[0x4B9]){ k[3]=b[1]; k[4]=b[2]; k[5]=b[3]; k[6]=b[4]; k[7]=b[5]; k[8]=b[6]; } else { k[3]=r[0x4D0]; k[4]=r[0x4D1]; k[5]=r[0x4D2]; k[6]=r[0x4D3]; k[7]=r[0x4D4]; k[8]=r[0x4D6]; } }
    if(ok && !memcmp(gs[4+i],k,sizeof k)) continue; memcpy(gs[4+i],k,sizeof k);
    glColorMaski(i,(cm&0xF)!=0,(cm&0xF0)!=0,(cm&0xF00)!=0,(cm&0xF000)!=0);
    if(en){ glEnablei(GL_BLEND,i);
      /* hw always uses the alpha fields, separate_alpha doesn't disable them (yuzu agrees). menus' alpha masks need this */
      if(r[0x4B9]){ glBlendEquationSeparatei(i,blend_eq(b[1]),blend_eq(b[4]? b[4] : b[1]));
        glBlendFuncSeparatei(i,blend_factor(b[2]),blend_factor(b[3]),blend_factor(b[5]? b[5] : b[2]),blend_factor(b[6]? b[6] : b[3])); }
      else { glBlendEquationSeparatei(i,blend_eq(r[0x4D0]),blend_eq(r[0x4D3]? r[0x4D3] : r[0x4D0]));
        glBlendFuncSeparatei(i,blend_factor(r[0x4D1]),blend_factor(r[0x4D2]),blend_factor(r[0x4D4]? r[0x4D4] : r[0x4D1]),blend_factor(r[0x4D6]? r[0x4D6] : r[0x4D2])); } }
    else glDisablei(GL_BLEND,i);
  }
  { GRP(12, r[0x591],r[0x592],r[0x4ED],r[0x546]){
    if(r[0x591]){ glEnable(GL_PRIMITIVE_RESTART); glPrimitiveRestartIndex(r[0x592]); } else glDisable(GL_PRIMITIVE_RESTART);
    { float lw; memcpy(&lw,&r[0x4ED],4); if(lw>0 && lw<64) glLineWidth(lw); }
    { float ps; memcpy(&ps,&r[0x546],4); if(ps>0 && ps<256) glPointSize(ps); } } }
#undef GRP
}

/* ============================================================ drawing */
static u32 attr_count(u32 size){ switch(size){ case 0x01: return 4; case 0x02: return 3; case 0x03: return 4; case 0x04: return 2; case 0x05: return 3; case 0x0A: return 4; case 0x0F: return 2;
  case 0x12: return 1; case 0x13: return 3; case 0x18: return 2; case 0x1B: return 1; case 0x1D: return 1; case 0x30: return 4; case 0x31: return 3; } return 4; }

static u32 attr_bits(u32 size){ switch(size){ case 0x01: case 0x02: case 0x04: case 0x12: return 32; case 0x03: case 0x05: case 0x0F: case 0x1B: return 16; case 0x30: case 0x31: return 0; } return 8; }

/* a vertex attribute format (the hardware's size code, type 1 snorm 2 unorm 3 sint 4 uint 5 uscaled 6 sscaled 7 float,
   BGRA order) as GL's glVertexAttrib(I)Pointer arguments, and as the format word of an instanced attribute the vertex
   shader reads itself (shader.c g_ia_glsl: count | bits<<4 | type<<12 | bgra<<16 | packed<<20) */
static u32 va_fmt(u32 size, u32 ty, int bgra, GLint* gcnt, GLenum* gt_, GLboolean* norm_){
  u32 cnt=attr_count(size), bits=attr_bits(size);
  GLenum gt; GLboolean norm= ty==1||ty==2;
  if(size==0x30) gt= ty==1? GL_INT_2_10_10_10_REV : GL_UNSIGNED_INT_2_10_10_10_REV;
  else if(size==0x31) gt=GL_UNSIGNED_INT_10F_11F_11F_REV;
  else if(ty==7) gt= bits==32? GL_FLOAT : GL_HALF_FLOAT;
  else if(ty==1||ty==3||ty==6) gt= bits==32? GL_INT : bits==16? GL_SHORT : GL_BYTE;
  else gt= bits==32? GL_UNSIGNED_INT : bits==16? GL_UNSIGNED_SHORT : GL_UNSIGNED_BYTE;
  int bg= bgra && cnt==4; GLint gc= bg? GL_BGRA : (GLint)cnt; if(bg) norm=GL_TRUE;   /* GL takes BGRA normalized only */
  u32 t= bg && ty!=1? 2u : ty, pk= size==0x30? 1u : size==0x31? 2u : 0u;
  if(gcnt) *gcnt=gc; if(gt_) *gt_=gt; if(norm_) *norm_=norm;
  return cnt|(bits<<4)|(t<<12)|((u32)bg<<16)|(pk<<20); }
/* instanced attributes read by the vertex shader (shader.h), checked once against the hardware vertex fetch: each
   format, four instances from a base instance (one in three with divisor 2), at unaligned offsets for the 8- and 16-bit
   ones. Any difference, or a shader that doesn't compile, turns it off (logged). The programs and the vertex array stay:
   glq's uniform-location cache is by program name, so a deleted one's name must not come back */
static int ia_selftest(void){
  static const u8 tf[][3]={{0x01,7,0},{0x02,7,0},{0x04,7,0},{0x12,7,0},{0x03,7,0},{0x05,7,0},{0x0F,7,0},{0x1B,7,0},{0x0A,2,0},{0x0A,2,1},{0x0A,1,0},
    {0x0A,5,0},{0x0A,6,0},{0x13,2,0},{0x18,1,0},{0x1D,2,0},{0x03,2,0},{0x03,1,0},{0x0F,6,0},{0x05,5,0},{0x30,2,0},{0x30,1,0},{0x30,5,0},{0x31,7,0},
    {0x0A,4,0},{0x0A,3,0},{0x0F,3,0},{0x0F,4,0},{0x12,4,0},{0x01,3,0},{0x1D,4,0}};
  u8 data[512]; u32 x=0x2545F491u; for(int i=0;i<512;i++){ x=x*1664525u+1013904223u; data[i]=(u8)(x>>24); }
  const int rb_bind=g_ia_bind+1; char err[1024]; err[0]=0; int fail=0, live=0; int tr= getenv("SWR_TRACE_IA_CHECK")!=NULL;
  GLuint hw[3]={0}, fe[3]={0};
  static const char* const ty3[3]={"vec4","uvec4","ivec4"}; static const char* const out3[3]={"floatBitsToUint(%s)","%s","uvec4(%s)"};
  static const char* const cv3[3]={"swr_iaf(q,p.z)","swr_iau(q,p.z)","ivec4(swr_iau(q,p.z))"};
  for(int k=0;k<3 && !fail;k++){
    char o1[64], o2[64], fetch[1024]; snprintf(o1,sizeof o1,out3[k],"a"); snprintf(o2,sizeof o2,out3[k],"in_attr0");
    snprintf(fetch,sizeof fetch,g_ia_fetch,0,0,0,0,0,0,0,cv3[k]);
    size_t n=strlen(g_ia_glsl)+4096; char* a=malloc(n); char* b=malloc(n);
    snprintf(a,n,"#version 440 core\nlayout(location=0) in %s a;\nlayout(std430, binding=%d) buffer SWR_R { uvec4 v[]; } res;\nvoid main(){ res.v[gl_InstanceID]=%s; gl_Position=vec4(0.0); }\n",ty3[k],rb_bind,o1);
    snprintf(b,n,"#version 440 core\n#extension GL_ARB_shader_draw_parameters : require\n%s in_attr0;\nlayout(std430, binding=%d) readonly buffer SWR_IA0 { uint d[]; } swr_ia0;\n"
      "uniform uvec4 swr_iap[1];\n%slayout(std430, binding=%d) buffer SWR_R { uvec4 v[]; } res;\nvoid main(){\n%s  res.v[gl_InstanceID]=%s; gl_Position=vec4(0.0); }\n",ty3[k],g_ia_bind,g_ia_glsl,rb_bind,fetch,o2);
    GLuint sa=compile(GL_VERTEX_SHADER,a,err,sizeof err), sb= sa? compile(GL_VERTEX_SHADER,b,err,sizeof err) : 0;
    if(sa && sb){ hw[k]=link2(sa,0,0); fe[k]=link2(sb,0,0); }
    if(sa) glDeleteShader(sa); if(sb) glDeleteShader(sb); free(a); free(b);
    if(!hw[k] || !fe[k]){ LOG("gpu: instanced attribute check: test shader %d not built: %.300s\n",k,err[0]? err : "link failed"); fail=1; } }
  GLuint vb=0, rb[2]={0,0}, vao=0;
  if(!fail){
    glGenVertexArrays(1,&vao); glBindVertexArray(vao);
    glGenBuffers(1,&vb); glBindBuffer(GL_ARRAY_BUFFER,vb); glBufferData(GL_ARRAY_BUFFER,sizeof data,data,GL_STATIC_DRAW);
    glGenBuffers(2,rb); for(int k=0;k<2;k++){ glBindBuffer(GL_SHADER_STORAGE_BUFFER,rb[k]); glBufferData(GL_SHADER_STORAGE_BUFFER,64,NULL,GL_DYNAMIC_READ); }
    glEnable(GL_RASTERIZER_DISCARD); }
  for(u32 t=0;t<sizeof tf/sizeof tf[0] && !fail;t++){
    u32 size=tf[t][0], ty=tf[t][1]; int bgra=tf[t][2]; GLint gc; GLenum gt; GLboolean nm; u32 fmt=va_fmt(size,ty,bgra,&gc,&gt,&nm);
    int k= ty==4? 1 : ty==3? 2 : 0; u32 bits=attr_bits(size); u32 off= bits==8? 5 : bits==16? 6 : 4, stride=24, div= t%3==0? 2 : 1;
    u32 res[2][16]; static const u32 zero[16];
    for(int path=0;path<2;path++){
      glBindBuffer(GL_SHADER_STORAGE_BUFFER,rb[path]); glBufferSubData(GL_SHADER_STORAGE_BUFFER,0,64,zero);
      glBindBufferBase(GL_SHADER_STORAGE_BUFFER,(GLuint)rb_bind,rb[path]);
      if(path==0){ glBindBuffer(GL_ARRAY_BUFFER,vb); if(k) glVertexAttribIPointer(0,gc,gt,(GLsizei)stride,(void*)(size_t)off); else glVertexAttribPointer(0,gc,gt,nm,(GLsizei)stride,(void*)(size_t)off);
        glVertexAttribDivisor(0,div); glEnableVertexAttribArray(0); glUseProgram(hw[k]); }
      else { glDisableVertexAttribArray(0); glBindBufferBase(GL_SHADER_STORAGE_BUFFER,(GLuint)g_ia_bind,vb); glUseProgram(fe[k]);
        u32 p[4]={off,stride,fmt,div}; glq_prog_uniform_iap(fe[k],1,p); }
      glDrawArraysInstancedBaseInstance(GL_POINTS,0,1,4,3);
      glMemoryBarrier(GL_BUFFER_UPDATE_BARRIER_BIT);
      glBindBuffer(GL_SHADER_STORAGE_BUFFER,rb[path]); glGetBufferSubData(GL_SHADER_STORAGE_BUFFER,0,64,res[path]); }
    for(int e=0;e<16;e++) if(res[0][e]) live=1;   /* the draws ran (all zeros would match too) */
    if(tr) LOG("gpu: instanced attribute check: format %02x type %u%s divisor %u: hardware %08x %08x %08x %08x / %08x %08x %08x %08x, shader %08x %08x %08x %08x / %08x %08x %08x %08x\n",size,ty,bgra? " BGRA" : "",div,
      res[0][0],res[0][1],res[0][2],res[0][3],res[0][12],res[0][13],res[0][14],res[0][15],res[1][0],res[1][1],res[1][2],res[1][3],res[1][12],res[1][13],res[1][14],res[1][15]);
    for(int e=0;e<16 && !fail;e++){ u32 h=res[0][e], f=res[1][e]; if(h==f) continue;
      if(!k){ float fh, ff; memcpy(&fh,&h,4); memcpy(&ff,&f,4);
        if((fh!=fh && ff!=ff) || fabsf(fh-ff)<=1e-6f*fmaxf(1.f,fabsf(fh))) continue; }
      LOG("gpu: instanced attribute check: format %02x type %u%s, instance %d component %d: hardware %08x, shader %08x\n",size,ty,bgra? " BGRA" : "",e/4,e%4,h,f); fail=1; } }
  if(!fail && !live){ LOG("gpu: instanced attribute check: the test draws wrote nothing\n"); fail=1; }
  if(vao){ glDisableVertexAttribArray(0); glVertexAttribDivisor(0,0); glBindVertexArray(0); glDisable(GL_RASTERIZER_DISCARD); glUseProgram(0);
    glBindBufferBase(GL_SHADER_STORAGE_BUFFER,(GLuint)rb_bind,0); glBindBufferBase(GL_SHADER_STORAGE_BUFFER,(GLuint)g_ia_bind,0); glBindBuffer(GL_SHADER_STORAGE_BUFFER,0); glBindBuffer(GL_ARRAY_BUFFER,0);
    glDeleteBuffers(1,&vb); glDeleteBuffers(2,rb); }
  return !fail; }

static GLenum topo(u32 t){ switch(t){ case 0: return GL_POINTS; case 1: return GL_LINES; case 2: return GL_LINE_LOOP; case 3: return GL_LINE_STRIP; case 4: return GL_TRIANGLES; case 5: return GL_TRIANGLE_STRIP;
  case 6: return GL_TRIANGLE_FAN; case 10: return GL_LINES_ADJACENCY; case 11: return GL_LINE_STRIP_ADJACENCY; case 12: return GL_TRIANGLES_ADJACENCY; case 13: return GL_TRIANGLE_STRIP_ADJACENCY; case 14: return GL_PATCHES; } return GL_TRIANGLES; }

void r3d_cb_bind_gl(GpuChannel* ch, int stage, u32 v){
  u32* r=ch->r3d; u32 idx=(v>>4)&31; if(stage>4 || idx>=18) return;
  if(v&1){ g_cb.cb[stage][idx]=((u64)r[0x8E1]<<32)|r[0x8E2]; g_cb.cbsize[stage][idx]=r[0x8E0]; }
  else { g_cb.cb[stage][idx]=0; g_cb.cbsize[stage][idx]=0; } }

/* full draw capture to screenshots/draw_N/ for replaying elsewhere */
static void cap_write(const char* dir, const char* name, const void* d, size_t n){ char p[300]; snprintf(p,sizeof p,"%s/%s",dir,name); FILE* f=fopen(p,"wb"); if(f){ fwrite(d,1,n,f); fclose(f); } }

static void cap_mem(const char* dir, const char* name, u64 gva, u64 n){ if(!gva||!n) return; if(n>(1u<<20)) n=1u<<20; u8* b=malloc(n); gmem_read(gva,b,n); cap_write(dir,name,b,n); free(b); }

static void capture_draw(GpuChannel* ch, int indexed, u32 first, u32 count){
  static int ncap; if(ncap>=8) return; ncap++;
  u32* r=ch->r3d; char dir[128]; plat_mkdir("captures"); snprintf(dir,sizeof dir,"captures/draw_%d",ncap); plat_mkdir(dir);
  cap_write(dir,"regs.bin",r,0x1000*4);
  { char info[256]; int n=snprintf(info,sizeof info,"indexed=%d first=%u count=%u\n",indexed,first,count); cap_write(dir,"draw.txt",info,(size_t)n); }
  u64 code=((u64)r[0x582]<<32)|r[0x583];
  for(int i=0;i<6;i++){ u32 cfg=r[0x800+i*0x10]; if(i!=1 && !(cfg&1)) continue; char nm[32]; snprintf(nm,sizeof nm,"shader%d.bin",i); cap_mem(dir,nm,code+r[0x801+i*0x10],0x8000);
    u8* cb=malloc(0x8000); gmem_read(code+r[0x801+i*0x10],cb,0x8000); ShaderInfo si; memset(&si,0,sizeof si); char* g=shader_to_glsl(cb,0x8000,i==1? ST_VS : i==5? ST_FS : ST_GS,&si);
    if(g){ snprintf(nm,sizeof nm,"shader%d.glsl",i); cap_write(dir,nm,g,strlen(g)); free(g); } free(cb); }
  for(int st=0;st<5;st++) for(int i=0;i<18;i++) if(g_cb.cb[st][i]){ char nm[32]; snprintf(nm,sizeof nm,"cb_%d_%d.bin",st,i); u32 sz=g_cb.cbsize[st][i]; cap_mem(dir,nm,g_cb.cb[st][i],sz? sz : 16); }
  for(int b=0;b<16;b++){ u32* va=&r[0x700+b*4]; if(!(va[0]&0x1000)) continue; u64 start=((u64)va[1]<<32)|va[2]; u64 lim=((u64)r[0x7C0+b*2]<<32)|r[0x7C1+b*2];
    char nm[32]; snprintf(nm,sizeof nm,"vb_%d.bin",b); if(lim>=start) cap_mem(dir,nm,start,lim-start+1); }
  if(indexed){ u32 fmt=r[0x5F6]; u32 isz= fmt==0? 1 : fmt==1? 2 : 4; u64 ia=((u64)r[0x5F2]<<32)|r[0x5F3]; cap_mem(dir,"ib.bin",ia,(u64)(first+count)*isz); }
  { u64 tb=((u64)r[0x55D]<<32)|r[0x55E], sb=((u64)r[0x557]<<32)|r[0x558]; cap_mem(dir,"tic.bin",tb,0x8000); cap_mem(dir,"tsc.bin",sb,0x4000); }
  LOG("gpu: draw captured in %s\n",dir);
}
/* NVN ssbo table at c0[0x110+16k]: u64 addr + u32 size, for LDG */
#ifndef GL_SHADER_STORAGE_BUFFER
#define GL_SHADER_STORAGE_BUFFER 0x90D2
#endif
static GLuint g_sbuf[3][16];
static GLuint buf_cached(GLenum target, u64 start, u64 len);
static GLenum img_fmt(GLenum f);
/* image stores in vertex and pixel shaders (SUST): bind each image the shader writes at this draw, units 0-3 for the
   vertex stage and 4-7 for the pixel stage (shader.c), and make the next draw see the writes. The written texture is
   marked GPU-written, so it is sampled as it is instead of being reloaded from memory (or, for an empty 3D volume,
   replaced by a neutral table) */
static int g_img_pending;
static void bind_imgs(GpuChannel* ch, int stage, Sh* s){
  if(stage==0 && g_img_pending){ glMemoryBarrier(0x20|0x08|0x100);   /* image access | texture fetch | texture update */ g_img_pending=0; }
  if(!s || !s->si.nimg) return;
  u32* r=ch->r3d; u32 tcb=r[0x982]&31; u64 tic_base=((u64)r[0x55D]<<32)|r[0x55E]; int base= stage==4? 4 : 0;
  for(int i=0;i<s->si.nimg && i<4;i++){ u32 cb= s->si.img[i].bindless? (u32)(s->si.img[i].bl_cbuf&31) : tcb; u32 h=0; u64 cba= cb<18? g_cb.cb[stage][cb] : 0;
    if(cba) gmem_read(cba+(u64)s->si.img[i].cbuf_off*4,&h,4);
    u32 tic[8]; gmem_read(tic_base+(u64)(h&0xFFFFF)*32ull,tic,32); Tex* t= h? tex_from_tic(tic) : NULL; GLenum f= t? img_fmt(t->f.ifmt) : 0;
    if(t && f){ int ty=s->si.img[i].type; glBindImageTexture(base+i,t->id,0,(ty==2||ty==4||ty==5)? GL_TRUE : GL_FALSE,0,GL_WRITE_ONLY,f); t->gpu_written=1; t->wgen++; g_img_pending=1;
      static int said; if(said<8){ said++; LOG("gpu: %s shader writes image %ux%ux%u at %llx (format %x)\n",stage==4? "pixel" : "vertex",t->w,t->h,t->d,(unsigned long long)t->gva,f); } }
    else { glBindImageTexture(base+i,0,0,GL_FALSE,0,GL_WRITE_ONLY,GL_R32F); static int said; if(said<4){ said++; LOG("gpu: image %d of a %s shader without a usable texture (handle %x)\n",i,stage==4? "pixel" : "vertex",h); } } } }

/* Global buffers written by vertex/pixel shaders (STG) stay on the GPU: one GL buffer per address, kept between draws.
   Metroid Prime 4 builds its light list in the first draw of each frame (a vertex shader writing the buffer every lit
   material reads); each draw used to get a fresh copy from guest memory, which never sees GPU writes, so materials read
   stale light data (the arm cannon one flat colour that changed from run to run). A buffer is refilled from guest
   memory only when the CPU changed it (hash); later reads inside its range bind it at an offset. SWR_NO_GPU_SSBO=1: off */
typedef struct { u64 addr; u32 size; GLuint id; u64 hash; GLuint rb; u8* rb_ptr; u32 rb_size; GLsync rb_fence; int written, atomic_now; u32* last; } GwBuf;
static GwBuf g_gw[32]; static int g_gw_sync; static int g_ngw, g_gw_pending, g_gw_off=-1; static GLint g_ssbo_align;
static GwBuf* gw_find(u64 a){ for(int i=0;i<g_ngw;i++) if(a>=g_gw[i].addr && a<g_gw[i].addr+g_gw[i].size) return &g_gw[i]; return NULL; }
/* scan-visor diagnostics: which counter words changed, GPU (atomics) or CPU (the game resetting/reading them) */
static void gw_diff(const char* who, GwBuf* g, const u8* now, u32 n){
  static int lines; if(!g->last || lines>=600 || g->size<1024 || g->size>16384) return; u32 cnt=0; char buf[600]; int o=0;
  for(u32 k=0;k+4<=n && k<g->size;k+=4){ u32 v; memcpy(&v,now+k,4); if(v!=g->last[k/4]){ if(cnt<10 && o<520) o+=snprintf(buf+o,sizeof buf-o," [%u] %u->%u",k/4,g->last[k/4],v); cnt++; } }
  if(cnt){ lines++; LOG("gpu: %llx %s changed %u words:%s\n",(unsigned long long)g->addr,who,cnt,buf); } }
static GwBuf* gw_get(u64 a, u32 n){
  static u8* tmp; static size_t cap; if(cap<n){ tmp=realloc(tmp,n); cap=n; } if(!tmp) return NULL;
  gmem_read(a,tmp,n); u64 h=fast_hash(tmp,n,3);
  GwBuf* g=NULL; for(int i=0;i<g_ngw;i++) if(g_gw[i].addr==a){ g=&g_gw[i]; break; }
  if(!g){ if(g_ngw>=32) return NULL; g=&g_gw[g_ngw++]; memset(g,0,sizeof *g); g->addr=a; glGenBuffers(1,&g->id);
    static int said; if(said<8){ said++; LOG("gpu: global buffer %llx (%u bytes) is written by shaders: kept on the GPU between draws\n",(unsigned long long)a,n); } }
  if(g->size<n){ g->size=n; glBindBuffer(GL_SHADER_STORAGE_BUFFER,g->id); glBufferData(GL_SHADER_STORAGE_BUFFER,n,tmp,GL_DYNAMIC_COPY); g->hash=h;
    free(g->last); g->last=malloc(n); if(g->last) memcpy(g->last,tmp,n); }   /* the shadow follows the GPU copy */
  else if(g->hash!=h){ gw_diff("CPU",g,tmp,n); if(g->last) memcpy(g->last,tmp,n<g->size? n : g->size);
    glBindBuffer(GL_SHADER_STORAGE_BUFFER,g->id); glBufferSubData(GL_SHADER_STORAGE_BUFFER,0,n,tmp); g->hash=h; }   /* the CPU wrote new input */
  return g; }
/* Small shader-written buffers go back to guest memory, a frame or two late like a hw readback: Prime 4's scan visor
   counts the target's pixels with an atomic add and the game's CPU code reads that count; kept only on the GPU the
   count stayed 0 in memory and no scan ever finished. Copied on the GPU into a persistently mapped buffer behind a
   fence, written to memory when the fence is done. The light lists (80 KB, read only by the GPU) are left alone */
/* Atomic counters a draw just updated go back to guest memory right away (a sync with the GL thread, only while such a
   draw runs: Prime 4's scan visor). The game reads them once its frame fence is done; the async copy below came a
   frame or two late, after the game had read 0 and reset the counter, so the scan never progressed */
static void gw_sync(void){
  if(!g_gw_sync) return; g_gw_sync=0;
  static int off=-1; if(off<0) off=getenv("SWR_NO_GW_SYNC")!=NULL;
  glMemoryBarrier(0x2000|0x200);   /* storage | buffer update */
  for(int i=0;i<g_ngw;i++){ GwBuf* g=&g_gw[i]; if(!g->atomic_now) continue; g->atomic_now=0; if(off) continue;
    u8* dst=gmem_ptr(g->addr,g->size); if(!dst || !g->last) continue;
    /* only the words the GPU changed go back: the buffer is sized to the end of the mapping (7.5 KB for the scan
       visor's 252-byte counter block) and the rest is live game data the CPU may have written since the upload; a
       whole copy put the stale upload back over it */
    static u32* gb; static u32 gbn; if(gbn<g->size){ free(gb); gb=malloc(g->size); gbn= gb? g->size : 0; } if(!gb) continue;
    glBindBuffer(GL_SHADER_STORAGE_BUFFER,g->id); glGetBufferSubData(GL_SHADER_STORAGE_BUFFER,0,g->size,gb);
    gw_diff("GPU",g,(const u8*)gb,g->size);
    for(u32 k=0;k<g->size/4;k++) if(gb[k]!=g->last[k]){ memcpy(dst+k*4,&gb[k],4); g->last[k]=gb[k]; }
    g->hash=fast_hash((const u8*)g->last,g->size,3); gpu_mem_written(g->addr,g->size); g->written=0;   /* CPU words that differ re-upload */
    static u64 seen_a[16]; static u32 seen_n[16]; int si_=-1; for(int q=0;q<16;q++) if(seen_a[q]==g->addr || !seen_a[q]){ if(!seen_a[q]) seen_a[q]=g->addr; si_=q; break; }
    int said= si_<0? 99 : (int)(seen_n[si_]<4? 0 : (seen_n[si_]%120==0? 0 : 99)); if(si_>=0) seen_n[si_]++;   /* each buffer: its first 4, then every 120th */
    if(said<6){ u32 nz=0, mx=0; for(u32 k=0;k+4<=g->size;k+=4){ u32 v; memcpy(&v,dst+k,4); if(v){ nz++; if(v>mx) mx=v; } }
      LOG("gpu: atomic counters at %llx (%u bytes) back in memory: %u nonzero, largest %u\n",(unsigned long long)g->addr,g->size,nz,mx); } } }
void gpu_gl_gw_sync(void){ if(g_gl && g_gw_sync) gw_sync(); }   /* gpu.c / gpu_engines.c: before semaphore releases */
static void gw_writeback(void){
  { static int off=-1; if(off<0) off=getenv("SWR_NO_WRITEBACK")!=NULL; if(off) return; }
  if(!rb_procs()) return;
  for(int i=0;i<g_ngw;i++){ GwBuf* g=&g_gw[i]; if(g->size>65536) continue;
    if(g->rb_fence){ GLenum r=p_rbcws(g->rb_fence,0,0); if(r!=GL_ALREADY_SIGNALED && r!=GL_CONDITION_SATISFIED) continue;
      p_rbds(g->rb_fence); g->rb_fence=0; u8* dst=gmem_ptr(g->addr,g->rb_size);
      if(dst && g->rb_ptr){ memcpy(dst,g->rb_ptr,g->rb_size); g->hash=fast_hash(g->rb_ptr,g->rb_size,3); gpu_mem_written(g->addr,g->rb_size);
        static int said; if(!said){ said=1; LOG("gpu: shader-written buffer %llx (%u bytes) copied back to memory for the game\n",(unsigned long long)g->addr,g->rb_size); } } }
    if(!g->written || g->rb_fence) continue; g->written=0;
    if(!g->rb || g->rb_size!=g->size){ if(g->rb) glDeleteBuffers(1,&g->rb); glGenBuffers(1,&g->rb); glBindBuffer(GL_COPY_WRITE_BUFFER,g->rb);
      p_rbbs(GL_COPY_WRITE_BUFFER,g->size,NULL,GL_MAP_READ_BIT|GL_MAP_PERSISTENT_BIT|GL_MAP_COHERENT_BIT);
      g->rb_ptr=(u8*)p_rbmap(GL_COPY_WRITE_BUFFER,0,g->size,GL_MAP_READ_BIT|GL_MAP_PERSISTENT_BIT|GL_MAP_COHERENT_BIT); g->rb_size=g->size;
      if(!g->rb_ptr) continue; }
    glMemoryBarrier(0x2000 /* storage */);
    glBindBuffer(GL_COPY_READ_BUFFER,g->id); glBindBuffer(GL_COPY_WRITE_BUFFER,g->rb); glCopyBufferSubData(GL_COPY_READ_BUFFER,GL_COPY_WRITE_BUFFER,0,0,g->size);
    g->rb_fence=p_rbfs(GL_SYNC_GPU_COMMANDS_COMPLETE,0); } }
static void bind_gbufs(int stage, Sh* s){
  if(g_gw_off<0){ g_gw_off=getenv("SWR_NO_GPU_SSBO")!=NULL; glGetIntegerv(0x90DF /* SHADER_STORAGE_BUFFER_OFFSET_ALIGNMENT */,&g_ssbo_align); if(g_ssbo_align<=0) g_ssbo_align=256; }
  if(stage==0 && g_gw_pending){ glMemoryBarrier(0x2000|0x200|0x1); g_gw_pending=0; }   /* storage | buffer update | vertex attrib: the last draw's writes */
  if(!s->si.ngbuf) return; int slot= stage==0? 0 : stage==4? 1 : 2; u64 cb0=g_cb.cb[stage][0];
  static u8* tmp; static size_t cap;
  for(int i=0;i<s->si.ngbuf && i<16;i++){
    if(!g_sbuf[slot][i]) glGenBuffers(1,&g_sbuf[slot][i]);
    /* the address from its constant buffer; the size from NVN's table, or for a bare pointer (the game's own) as much
       contiguous GPU memory as is mapped from it, up to 1 MB */
    u64 addr=0; u32 size=16; u32 bank=s->si.gbuf_cbuf_idx[i]; u64 cbb= bank<18? g_cb.cb[stage][bank] : 0; (void)cb0;
    if(cbb){ u32 v[3]; gmem_read(cbb+s->si.gbuf_cbuf_off[i],v,12); addr=((u64)v[1]<<32)|v[0]; size= s->si.gbuf_sized[i]? v[2] : 0; }
    if(addr && !s->si.gbuf_sized[i]){ extern u64 gmmu_run(u64,u64,u64*); u64 cpu=0; u64 run=gmmu_run(addr,1u<<20,&cpu); size= run>16? (u32)run : 16; }
    { u32 nv[4]={0,0,0,0}; if(cbb) gmem_read(cbb+s->si.gbuf_cbuf_off[i],nv,16);
      trace_note("  %s gbuf%d: cb%u[0x%x] -> address %llx, next words %08x %08x, %s, bound %u bytes\n",stage==0? "vs" : "fs",i,bank,s->si.gbuf_cbuf_off[i],(unsigned long long)addr,nv[2],nv[3],s->si.gbuf_sized[i]? "size from NVN's table" : "size from the mapping",size); }
    if(!size) size=16; if(size>(16u<<20)) size=16u<<20; size=(size+3)&~3u;
    if(addr && !g_gw_off){ int wr=(s->si.gbuf_wmask>>i)&1;
      if(wr){ GwBuf* g=gw_get(addr,size); if(g){ glBindBufferBase(GL_SHADER_STORAGE_BUFFER,swr_gb_bind(slot,i),g->id); g_gw_pending=1; g->written=1; if((s->si.gbuf_amask>>i)&1 && g->size<=65536){ g->atomic_now=1; g_gw_sync=1; } trace_note("    -> written: kept on the GPU\n"); continue; } }
      else { GwBuf* g=gw_find(addr); u64 o= g? addr-g->addr : 0;
        if(g && !(o%(u64)g_ssbo_align)){ u64 n=g->size-o; if(n>size) n=size; glBindBufferRange(GL_SHADER_STORAGE_BUFFER,swr_gb_bind(slot,i),g->id,(GLintptr)o,(GLsizeiptr)n); trace_note("    -> the GPU copy, offset %llu\n",(unsigned long long)o); continue; } } }
    { static int nc=-1; if(nc<0) nc=getenv("SWR_NO_SSBO_CACHE")!=NULL;
      if(!nc && addr && !((s->si.gbuf_wmask>>i)&1)){ GLuint id=buf_cached(GL_SHADER_STORAGE_BUFFER,addr,size); if(id){ glBindBufferBase(GL_SHADER_STORAGE_BUFFER,swr_gb_bind(slot,i),id); continue; } } }
    if(cap<size){ tmp=realloc(tmp,size); cap=size; }
    if(addr) gmem_read(addr,tmp,size); else memset(tmp,0,size);
    glBindBuffer(GL_SHADER_STORAGE_BUFFER,g_sbuf[slot][i]); glBufferData(GL_SHADER_STORAGE_BUFFER,size,tmp,GL_STREAM_DRAW);
    glBindBufferBase(GL_SHADER_STORAGE_BUFFER,swr_gb_bind(slot,i),g_sbuf[slot][i]); } }
/* persistent ring for cbufs (GL 4.4 buffer_storage): memcpy + glBindBufferRange, no 64K realloc per update.
   fences per segment so we never overwrite something the GPU is still reading */
#define UR_SEGS 4
static GLuint g_ur; static u8* g_ur_ptr; static u8* g_ur_cpu;   /* CPU copy of the ring: the mapping is write-combined, reading it back (the reuse compare) cost up to 250 ms a frame */ static u32 g_ur_size, g_ur_head, g_ur_align=256; static u64 g_ur_abs; static GLsync g_ur_f[UR_SEGS];
static PFNGLFENCESYNCPROC p_fs; static PFNGLCLIENTWAITSYNCPROC p_cws; static PFNGLDELETESYNCPROC p_ds;
static u64 st_ur_wait; static u32 g_ub_bound[64];

static void ur_init(void){
  if(g_gles || getenv("SWR_NO_UBO_RING")) return;
  PFNGLBUFFERSTORAGEPROC bs=(PFNGLBUFFERSTORAGEPROC)backend_gl_proc("glBufferStorage"); PFNGLMAPBUFFERRANGEPROC mbr=(PFNGLMAPBUFFERRANGEPROC)backend_gl_proc("glMapBufferRange");
  p_fs=(PFNGLFENCESYNCPROC)backend_gl_proc("glFenceSync"); p_cws=(PFNGLCLIENTWAITSYNCPROC)backend_gl_proc("glClientWaitSync"); p_ds=(PFNGLDELETESYNCPROC)backend_gl_proc("glDeleteSync");
  if(!bs || !mbr || !p_fs || !p_cws || !p_ds) return;
  GLint al=256; glGetIntegerv(GL_UNIFORM_BUFFER_OFFSET_ALIGNMENT,&al); if(al<16) al=16; g_ur_align=(u32)al;
  g_ur_size=32u<<20;
  GLuint b=0; glGenBuffers(1,&b); glBindBuffer(GL_UNIFORM_BUFFER,b);
  GLbitfield fl=GL_MAP_WRITE_BIT|GL_MAP_PERSISTENT_BIT|GL_MAP_COHERENT_BIT;
  bs(GL_UNIFORM_BUFFER,(GLsizeiptr)g_ur_size+65536,NULL,fl);
  u8* ptr= glGetError()==GL_NO_ERROR? (u8*)mbr(GL_UNIFORM_BUFFER,0,(GLsizeiptr)g_ur_size+65536,fl) : NULL;
  while(glGetError()!=GL_NO_ERROR){}
  if(!ptr) return;
  g_ur=b; g_ur_ptr=ptr; g_ur_cpu=malloc((size_t)g_ur_size+65536); }

static u32 ur_alloc(u32 sz){
  u32 need=(sz+g_ur_align-1)/g_ur_align*g_ur_align, seg=g_ur_size/UR_SEGS;
  u32 off=g_ur_head; if(off+need>g_ur_size){ g_ur_abs+=g_ur_size-off; off=0; }
  u32 cs=g_ur_head/seg; if(cs>=UR_SEGS) cs=UR_SEGS-1;
  u32 es=(off+need-1)/seg; if(es>=UR_SEGS) es=UR_SEGS-1;
  while(cs!=es){ if(g_ur_f[cs]) p_ds(g_ur_f[cs]); g_ur_f[cs]=p_fs(GL_SYNC_GPU_COMMANDS_COMPLETE,0);
    cs=(cs+1)%UR_SEGS;
    if(g_ur_f[cs]){ GLenum rr=p_cws(g_ur_f[cs],GL_SYNC_FLUSH_COMMANDS_BIT,0);
      if(rr==GL_TIMEOUT_EXPIRED){ st_ur_wait++; p_cws(g_ur_f[cs],GL_SYNC_FLUSH_COMMANDS_BIT,2000000000ull); }
      p_ds(g_ur_f[cs]); g_ur_f[cs]=0; } }
  g_ur_head=off+need; g_ur_abs+=need; return off; }
typedef struct { u64 a, gen, abs; u32 sz, epoch, off; } UrC;
static UrC urc[4096];

static void upload_cbufs_ring(int stage, Sh* s){
  extern u64 g_gw_gen; extern int gpu_mem_dirty_since(u64,u64,u64);
  int bb=(stage==0? 0 : stage==4? 1 : 2)*18;
  for(int i=0;i<18;i++){ if(!(s->si.cbuf_mask&(1u<<i))) continue;
    u64 a=g_cb.cb[stage][i]; u32 sz=g_cb.cbsize[stage][i]; if(sz>65536) sz=65536; if(!sz) sz=16;
    if(s->si.cbuf_max[i] && sz>s->si.cbuf_max[i]) sz=s->si.cbuf_max[i];   /* only the bytes the shader reads */
    UrC* e=&urc[(u32)((a>>4)^(a>>16)^(a>>28))&4095]; u32 off;
    /* same submit/address, not GPU-written, ring hasn't wrapped: reuse */
    if(a && e->a==a && e->epoch==g_submit_epoch && e->sz>=sz && g_ur_abs-e->abs<g_ur_size/2 && !gpu_mem_dirty_since(e->gen,a,sz) && gmem_ptr(a,sz) && !memcmp((g_ur_cpu? g_ur_cpu : g_ur_ptr)+e->off,gmem_ptr(a,sz),sz)){ off=e->off; st_cb_skip++; }
    else { st_cb_bytes+=sz; off=ur_alloc(sz); u8* dst=g_ur_ptr+off; u8* src= a? gmem_ptr(a,sz) : NULL;
      if(g_ur_cpu){ u8* c=g_ur_cpu+off; if(src) memcpy(c,src,sz); else if(a) gmem_read(a,c,sz); else memset(c,0,sz); memcpy(dst,c,sz); }   /* write-only to the mapping */
      else if(src) memcpy(dst,src,sz); else if(a) gmem_read(a,dst,sz); else memset(dst,0,sz);
      { static int lz=-2; if(lz==-2){ const char* e=getenv("SWR_DBG_LIGHTZERO"); lz= e? atoi(e) : -1; }   /* debugging: zero one light's colour in the pixel stage's cb7 */
        if(lz>=0 && stage==4 && i==7 && (u32)(48+80*lz+16)<=sz){ memset(dst+48+80*lz,0,16); if(g_ur_cpu) memset(g_ur_cpu+off+48+80*lz,0,16); e->a=0; } }
      if(a){ e->a=a; e->sz=sz; e->epoch=g_submit_epoch; e->gen=g_gw_gen; e->off=off; e->abs=g_ur_abs; } }
    if(g_ub_bound[bb+i]!=off+1){ glBindBufferRange(GL_UNIFORM_BUFFER,bb+i,g_ur,off,65536); g_ub_bound[bb+i]=off+1; } } }

static void upload_cbufs(int stage, Sh* s){
  if(g_ur_ptr){ upload_cbufs_ring(stage,s); return; }
  for(int i=0;i<18;i++){ if(!(s->si.cbuf_mask&(1u<<i))) continue;
    u64 a=g_cb.cb[stage][i]; u32 sz=g_cb.cbsize[stage][i]; if(sz>65536) sz=65536; if(!sz) sz=16;
    if(s->si.cbuf_max[i] && sz>s->si.cbuf_max[i]) sz=s->si.cbuf_max[i];   /* only the bytes the shader reads */
    static u8* last[5][18]; static u32 last_sz[5][18];
    if(!last[stage][i]) last[stage][i]=calloc(1,65536);
    /* Guest CPU writes are not in gpu_mem_written. Always compare current bytes;
       address/submission identity alone does not establish unchanged contents. */
    st_cb_bytes+=sz;
    u8* src= a? gmem_ptr(a,sz) : NULL; u8 tmp_local[256]; u8* tmp=NULL;
    if(!src){ static u8 big[65536]; tmp= sz<=256? tmp_local : big; if(a) gmem_read(a,tmp,sz); else memset(tmp,0,sz); src=tmp; }
    if(last_sz[stage][i]<sz || memcmp(last[stage][i],src,sz)){      /* exact compare */
      memcpy(last[stage][i],src,sz); last_sz[stage][i]=sz;
      glBindBuffer(GL_UNIFORM_BUFFER,g_ubuf[stage][i]); glBufferData(GL_UNIFORM_BUFFER,65536,NULL,GL_STREAM_DRAW); glBufferSubData(GL_UNIFORM_BUFFER,0,sz,src); }
    glBindBufferBase(GL_UNIFORM_BUFFER,(stage==0? 0 : stage==4? 1 : 2)*18+i,g_ubuf[stage][i]); } }
/* multi-bind (GL 4.4): a stage's textures + samplers in two calls, none if nothing changed.
   other glBindTexture users (uploads, creation) use g_scratch_unit */
typedef void (APIENTRY*PFN_BT_)(GLuint,GLsizei,const GLuint*);
static PFN_BT_ p_bt, p_bs; static int g_scratch_unit=-1;
static GLuint g_tb_last[3][32], g_sb_last[3][32]; static int g_tb_n[3], g_tb_ok[3]; static u64 st_tb_skip;

static void mb_init(void){
  if(g_gles || getenv("SWR_NO_MULTIBIND")) return;
  GLint mu=0; glGetIntegerv(GL_MAX_COMBINED_TEXTURE_IMAGE_UNITS,&mu); if(mu<65) return;
  p_bt=(PFN_BT_)backend_gl_proc("glBindTextures"); p_bs=(PFN_BT_)backend_gl_proc("glBindSamplers");
  if(!p_bt || !p_bs){ p_bt=p_bs=NULL; return; }
  g_scratch_unit=mu-1; glActiveTexture(GL_TEXTURE0+g_scratch_unit); }
/* sampler type mismatch (2D vs array, cube vs array): use a texture view */
static PFNGLTEXTUREVIEWPROC p_tview; static u64 st_tex_view;

static GLuint tex_view(Tex* t, GLenum want){
  if(!p_tview || !t) return 0;
  if(t->view && t->view_target==want) return t->view;
  GLenum a=t->target; u32 layers= a==GL_TEXTURE_2D? 1 : a==GL_TEXTURE_CUBE_MAP? 6 : t->d; u32 nl;
  int ok2d= a==GL_TEXTURE_2D||a==GL_TEXTURE_2D_ARRAY||a==GL_TEXTURE_CUBE_MAP||a==GL_TEXTURE_CUBE_MAP_ARRAY;
  if(!ok2d) return 0;
  if(want==GL_TEXTURE_2D) nl=1; else if(want==GL_TEXTURE_2D_ARRAY) nl=layers;
  else if(want==GL_TEXTURE_CUBE_MAP){ if(layers<6) return 0; nl=6; }
  else if(want==GL_TEXTURE_CUBE_MAP_ARRAY){ if(layers<6) return 0; nl=layers/6*6; }
  else return 0;
  if(t->f.fmt==0 && !t->f.compressed) return 0;
  if(t->view){ glDeleteTextures(1,&t->view); t->view=0; g_fb_sig_ok=0; }
  /* The one way such a view fails here is a cube view of a non-square texture: every texture is immutable (glTexStorage),
     the view keeps its format, the target pairs above are the compatible ones and the layer counts fit. Checked up front:
     the glGetError after it was a round trip to the GL thread, 15-32 ms whenever it was busy (a slow frame for each new
     texture that needed a view). SWR_VIEW_CHECK=1: ask the driver as before */
  if((want==GL_TEXTURE_CUBE_MAP || want==GL_TEXTURE_CUBE_MAP_ARRAY) && t->w!=t->h) return 0;
  GLuint v=0; glGenTextures(1,&v); p_tview(v,want,t->id,t->f.ifmt,0,t->levels,0,nl);
  { static int chk=-1; if(chk<0) chk=getenv("SWR_VIEW_CHECK")!=NULL; if(chk && glGetError()!=GL_NO_ERROR){ glDeleteTextures(1,&v); return 0; } }
  t->view=v; t->view_target=want; st_tex_view++;
  t->vswz[0]=GL_RED; t->vswz[1]=GL_GREEN; t->vswz[2]=GL_BLUE; t->vswz[3]=GL_ALPHA;
  return v; }

static void mb_reset(void){ g_tb_ok[0]=g_tb_ok[1]=g_tb_ok[2]=0; if(g_scratch_unit>=0) glActiveTexture(GL_TEXTURE0+g_scratch_unit); }

static int ifmt_signed(GLenum f){ return f==GL_RGBA8I||f==GL_RGBA16I||f==GL_RGBA32I||f==GL_RG8I||f==GL_RG16I||f==GL_RG32I||f==GL_R8I||f==GL_R16I||f==GL_R32I; }

/* FS key: integer textures (u/isampler) and integer RT outputs (u/ivec4) */
/* texture handle for a slot: from the texture cbuf, or for bindless from whatever bank the shader read.
   split handles (tex | sampler) are combined the same way the shader does it */
static u32 sh_tex_handle(int stage, u32 tcb, const ShTex* st){
  u32 bank=(st->bindless? st->bl_cbuf : tcb)&31; if(bank>=18) return 0;   /* 18 banks per stage */
  u64 cba=g_cb.cb[stage][bank]; u32 h= cba? gmem_r32(cba+st->cbuf_off*4) : 0;
  if(st->bindless && st->bl2){ u32 b2=st->bl2_cbuf&31; u64 c2= b2<18? g_cb.cb[stage][b2] : 0; if(c2) h|=gmem_r32(c2+st->bl2_off*4); }
  return h; }

/* A depth-stencil texture read for its stencil: on Maxwell each TIC component has its own type (S8Z24: R = stencil
   UINT, G = depth UNORM) and the swizzle picks which one a channel sees. Prime 4's scan visor reads .y = stencil (bit 7
   marks scan targets) to count the target's pixels; through a depth sampler it got nothing and no scan finished.
   Stencil read = every channel the shader reads comes from a UINT component */
static int tic_stencil_read(const Tex* t, const u32* tic, u8 cmask){
  { static int off=-1; if(off<0) off=getenv("SWR_NO_STENCIL_READ")!=NULL; if(off) return 0; }
  if(!t || !t->f.depth || t->f.fmt!=GL_DEPTH_STENCIL || !cmask) return 0;
  int any=0;
  for(int k=0;k<4;k++){ if(!((cmask>>k)&1)) continue; u32 src=(tic[0]>>(19+3*k))&7; if(src<2 || src>5) continue;   /* constant 0/1 */
    u32 ty=(tic[0]>>(7+3*(src-2)))&7; if(ty!=4) return 0; any=1; }
  return any; }
/* a stencil-mode view of a depth-stencil texture (recreated when the RT's storage is) */
static GLuint stencil_view(Tex* t){
  if(t->sview && t->sview_src==t->id) return t->sview;
  if(t->sview){ glDeleteTextures(1,&t->sview); t->sview=0; }
  if(!p_tview) return t->id;   /* no texture views: keep the depth texture (old behaviour) */
  GLuint v=0; glGenTextures(1,&v); p_tview(v,GL_TEXTURE_2D,t->id,t->f.ifmt,0,1,0,1);
  glBindTexture(GL_TEXTURE_2D,v); glTexParameteri(GL_TEXTURE_2D,GL_DEPTH_STENCIL_TEXTURE_MODE,GL_STENCIL_INDEX);
  glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MIN_FILTER,GL_NEAREST); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MAG_FILTER,GL_NEAREST);
  { GLint m[4]={GL_RED,GL_RED,GL_RED,GL_RED}; glTexParameteriv(GL_TEXTURE_2D,GL_TEXTURE_SWIZZLE_RGBA,m); }   /* stencil comes back in .r */
  t->sview=v; t->sview_src=t->id;
  static int said; if(!said){ said=1; LOG("gpu: depth-stencil texture %ux%u at %llx read for its stencil (stencil view)\n",t->w,t->h,(unsigned long long)t->gva); }
  return v; }

/* A normalized colour texture read through an integer TIC (component type UINT/SINT for the channels the shader reads):
   on hw the raw bits come back as integers. Prime 4's scan visor reads its object-ID buffer that way (8-bit IDs, bit 7 =
   scannable); through a float sampler it got 0..1 values and never found the target. Same-size integer format for a view */
static GLenum int_view_fmt(GLenum f, int sg){
  switch(f){ case GL_RGBA8: case GL_SRGB8_ALPHA8: case GL_RGBA8_SNORM: return sg? GL_RGBA8I : GL_RGBA8UI; case GL_RG8: case GL_RG8_SNORM: return sg? GL_RG8I : GL_RG8UI;
    case GL_R8: case GL_R8_SNORM: return sg? GL_R8I : GL_R8UI; case GL_RGBA16: case GL_RGBA16_SNORM: case GL_RGBA16F: return sg? GL_RGBA16I : GL_RGBA16UI;
    case GL_RG16: case GL_RG16_SNORM: case GL_RG16F: return sg? GL_RG16I : GL_RG16UI; case GL_R16: case GL_R16_SNORM: case GL_R16F: return sg? GL_R16I : GL_R16UI;
    case GL_R32F: return sg? GL_R32I : GL_R32UI; case GL_RG32F: return sg? GL_RG32I : GL_RG32UI; case GL_RGBA32F: return sg? GL_RGBA32I : GL_RGBA32UI;
    case GL_RGB10_A2: return GL_RGB10_A2UI; }
  return 0; }
/* 0: not an integer read; 1: unsigned; 2: signed */
static int tic_int_read(const Tex* t, const u32* tic, u8 cmask){
  { static int off=-1; if(off<0) off=getenv("SWR_NO_INT_VIEW")!=NULL; if(off) return 0; }
  if(!t || t->f.is_int || t->f.depth || t->f.compressed || t->f.astc || !cmask || t->target!=GL_TEXTURE_2D || !int_view_fmt(t->f.ifmt,0)) return 0;
  int kind=0;
  for(int k=0;k<4;k++){ if(!((cmask>>k)&1)) continue; u32 src=(tic[0]>>(19+3*k))&7; if(src<2 || src>5) continue;
    u32 ty=(tic[0]>>(7+3*(src-2)))&7; int kk= ty==4? 1 : ty==3? 2 : 0; if(!kk) return 0; if(kind && kind!=kk) return 0; kind=kk; }
  return kind; }
static GLuint int_view(Tex* t, int kind){
  GLenum f=int_view_fmt(t->f.ifmt,kind==2);
  if(t->iview && t->iview_src==t->id && t->iview_fmt==f) return t->iview;
  if(!p_tview || !f) return t->id;
  if(t->iview){ glDeleteTextures(1,&t->iview); t->iview=0; }
  GLuint v=0; glGenTextures(1,&v); p_tview(v,GL_TEXTURE_2D,t->id,f,0,1,0,1);
  glBindTexture(GL_TEXTURE_2D,v); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MIN_FILTER,GL_NEAREST); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MAG_FILTER,GL_NEAREST); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MAX_LEVEL,0);
  t->iview=v; t->iview_src=t->id; t->iview_fmt=f;
  static int said; if(said<8){ said++; LOG("gpu: %ux%u texture (format %x) at %llx read as integers through its TIC (integer view %x)\n",t->w,t->h,t->f.ifmt,(unsigned long long)t->gva,f); }
  return v; }

static Sh* fs_get_keyed(GpuChannel* ch, u64 addr){
  u32* r=ch->r3d; u32 ctl=r[0x487]; u32 count=ctl&15; if(count>8) count=8; u32 rm=0, rs=0;
  for(u32 i=0;i<count;i++){ u32 idx=(ctl>>(4+i*3))&7; u32* rt=&r[0x200+idx*0x10]; if(!rt[4]) continue; GlFmt f=rt_format(rt[4]); if(f.is_int){ rm|=1u<<i; if(ifmt_signed(f.ifmt)) rs|=1u<<i; } }
  g_fs_rtk=0; g_fs_rtm=0; g_fs_rts=0;
  Sh* s0=shader_get(addr,ST_FS,0,0); if(!s0) return s0;
  u32 tm=0, ts=0; int nt=s0->si.ntex; if(nt>32) nt=32;
  { static int dbg=-1, nc; if(dbg<0) dbg=getenv("SWR_DBG_DEPTHTEX")!=NULL; if(dbg && nc<5){ nc++; LOG("dbg depthtex: fs %016llx has %d textures\n",(unsigned long long)s0->hash,nt); } }
  if(nt){ u32 tcb=r[0x982]; u64 tic_base=((u64)r[0x55D]<<32)|r[0x55E]; u64 cba=g_cb.cb[4][tcb&31];
    for(int i=0;i<nt;i++){ ShTex* st=&s0->si.tex[i]; if(st->shadow) continue; u32 handle=sh_tex_handle(4,tcb,st); (void)cba;
      u32 tic[8]; gmem_read(tic_base+(handle&0xFFFFF)*32ull,tic,32); u32 ty=(tic[0]>>7)&7;
      u64 tq0=plat_ns(); Tex* t=tex_from_tic(tic); g_sh_tex_ns+=plat_ns()-tq0;
      { static int dbg=-1, nd; if(dbg<0) dbg=getenv("SWR_DBG_DEPTHTEX")!=NULL; static u32 seenf[128]; int nf=0; if(dbg){ u32 fk=tic[0]&0x7F; if(!seenf[fk]){ seenf[fk]=1; nf=1; } }
        static u64 it; it++; if(dbg && (it%5000)==0) LOG("dbg depthtex: %llu texture checks so far, fmt %x\n",(unsigned long long)it,tic[0]&0x7F);
        if(dbg && nd<400 && (nf || (tic[0]&0x7F)==0x29 || (tic[0]&0x7F)==0x2A || (tic[0]&0x7F)==0x2B || (tic[0]&0x7F)==0x30 || (tic[0]&0x7F)==0x2F)){ nd++; LOG("dbg depthtex: shader %016llx slot %d tic %08x t=%p depth=%d fmt=%x cmask=%x\n",(unsigned long long)s0->hash,i,tic[0],(void*)t,t? t->f.depth : -1,t? t->f.fmt : 0,st->cmask); } }
      if(t && t->f.depth){ static u64 seen[64]; static int ns; u64 k=s0->hash*31+(u64)i; int f=0; for(int q=0;q<ns;q++) if(seen[q]==k) f=1;
        if(!f && ns<64){ seen[ns++]=k; LOG("gpu: shader %016llx slot %d reads depth texture %ux%u (%s): TIC word %08x, channels %x, %s\n",(unsigned long long)s0->hash,i,t->w,t->h,
            t->f.fmt==GL_DEPTH_STENCIL? "depth+stencil" : "depth only",tic[0],st->cmask,tic_stencil_read(t,tic,st->cmask)? "STENCIL read" : "depth read"); } }
      int iv= tic_int_read(t,tic,st->cmask);
      if(t? (t->f.is_int || iv || tic_stencil_read(t,tic,st->cmask)) : (ty==3 || ty==4)){ tm|=1u<<i; if((t && ifmt_signed(t->f.ifmt)) || iv==2 || (!t && ty==3)) ts|=1u<<i; } } }
  rm&=s0->si.sph[18]? 0xFF : 0; if(!tm && !rm) return s0;
  g_fs_rtm=rm; g_fs_rts=rs; g_fs_rtk=rm*0x27D4EB2Fu ^ rs*0x165667B1u ^ 0x5A5A0000u;
  Sh* s=shader_get(addr,ST_FS,tm,ts); g_fs_rtk=0; g_fs_rtm=0; g_fs_rts=0; return s; }

/* A bindless slot whose handle comes from a constant buffer at a per-light index the shader computes: we resolve the
   static part of the offset only and can land on an entry with no texture (an all-zero TIC). Those read white, the
   neutral value for a light's projected mask, instead of black. Prime 4's volumetric fog multiplies its transmittance
   by 1 - mask inside each projected light: black made the morph ball's light a dark box over the scene */
static GLuint white_tex(void){
  static GLuint w; if(w) return w; static const u8 o[4]={255,255,255,255};
  glGenTextures(1,&w); glBindTexture(GL_TEXTURE_2D,w); glTexStorage2D(GL_TEXTURE_2D,1,GL_RGBA8,1,1); glTexSubImage2D(GL_TEXTURE_2D,0,0,0,1,1,GL_RGBA,GL_UNSIGNED_BYTE,o);
  mb_reset(); return w; }
/* transparent 0,0,0,0 for bad TICs; an empty GL unit returns opaque black */
static GLuint null_tex(GLenum tg){
  static GLuint n2, na, nc, nca; static const u8 z[4*6]={0};
  GLuint* p= tg==GL_TEXTURE_2D? &n2 : tg==GL_TEXTURE_2D_ARRAY? &na : tg==GL_TEXTURE_CUBE_MAP? &nc : tg==GL_TEXTURE_CUBE_MAP_ARRAY? &nca : NULL;
  if(!p) return 0; if(*p) return *p;
  glGenTextures(1,p); glBindTexture(tg,*p);
  if(tg==GL_TEXTURE_2D){ glTexStorage2D(tg,1,GL_RGBA8,1,1); glTexSubImage2D(tg,0,0,0,1,1,GL_RGBA,GL_UNSIGNED_BYTE,z); }
  else if(tg==GL_TEXTURE_CUBE_MAP){ glTexStorage2D(tg,1,GL_RGBA8,1,1); for(int f=0;f<6;f++) glTexSubImage2D(GL_TEXTURE_CUBE_MAP_POSITIVE_X+f,0,0,0,1,1,GL_RGBA,GL_UNSIGNED_BYTE,z); }
  else { int d= tg==GL_TEXTURE_CUBE_MAP_ARRAY? 6 : 1; glTexStorage3D(tg,1,GL_RGBA8,1,1,d); glTexSubImage3D(tg,0,0,0,0,1,1,d,GL_RGBA,GL_UNSIGNED_BYTE,z); }
  mb_reset(); return *p; }

static int getenv_cached_rminchk(void){ static int v=-1; if(v<0) v=getenv("SWR_NO_RMIN_RECHECK")!=NULL; return v; }
static int getenv_cached_rtswz(void){ static int v=-1; if(v<0) v=getenv("SWR_OLD_RT_SWIZZLE")!=NULL; return v; }   /* 1 = old behaviour, ignore reorders on RTs */
/* DLAA on the OpenGL renderer ([Graphics] dlss=1, dlss_gl.c runs NGX through Vulkan). Where it runs in the frame
   (see snxvk dlss.c; measured before the Metroid Prime 4 port, not re-measured for it): the scene is the last full-size R11G11B10F target read by
   a full-size R11G11B10F pass before the first small (<= 1/4 width) pass, i.e. the post-effects input. DLSS runs on it at
   its first read after it was drawn this frame, so post effects, bloom and the HUD get the anti-aliased image. A new
   target has to win 30 frames in a row before DLSS moves to it; 30 frames without one (menus, videos) drop it */
extern int snxvk_dlss_mode; extern int dlgl_failed(void);
extern void dlgl_queue(GLuint color, GLuint depth, GLuint mv, GLenum zfmt, u32 w, u32 h, float jx, float jy, int reset);
static struct {
  u64 reads[16]; int nreads; u64 written[8]; int nwritten;
  u64 cand, cand_z, last_z, frame_best, frame_best_z; int small_seen; u32 scene_w, scene_h; Tex* last_rt0;
  u64 stable, stable_z, chosen, chosen_z; int streak, missing, done, reset, evals, evaluated;
  Tex *need, *need_z;    /* DLSS runs before the draw that first reads the scene target */
} g_dlg;
static int dlg_on(void){ return snxvk_dlss_mode>0 && !g_gles && !dlgl_failed(); }
static int dlg_full_hdr(const Tex* t){ return t && t->f.ifmt==GL_R11F_G11F_B10F && g_dlg.scene_w && t->w==g_dlg.scene_w && t->h==g_dlg.scene_h; }
static int dlg_written(u64 a){ for(int i=0;i<g_dlg.nwritten;i++) if(g_dlg.written[i]==a) return 1; return 0; }
static Tex* dlg_find(u64 gva, int depth){ for(Tex* t=texh[hkey(gva)];t;t=t->next) if(t->gva==gva && t->is_rt && !!t->f.depth==depth) return t; return NULL; }
/* bind_textures: a render target about to be sampled. The chosen scene target's first read this frame runs DLSS */
static void dlg_read(Tex* t){
  if(!dlg_on() || !t->is_rt) return;
  if(dlg_full_hdr(t) && g_dlg.nreads<16){ int dup=0; for(int i=0;i<g_dlg.nreads;i++) dup|=g_dlg.reads[i]==t->gva; if(!dup) g_dlg.reads[g_dlg.nreads++]=t->gva; }
  if(g_dlg.done || !g_dlg.chosen || t->gva!=g_dlg.chosen || !dlg_written(t->gva)) return;
  g_dlg.done=1;
  Tex* z= g_dlg.chosen_z? dlg_find(g_dlg.chosen_z,1) : NULL;
  if(!z || z->w!=t->w || z->h!=t->h || t->target!=GL_TEXTURE_2D || z->target!=GL_TEXTURE_2D) return;
  g_dlg.need=t; g_dlg.need_z=z; }
/* r3d_draw_gl, after the draw's textures are bound: a new small pass ends the scene part of the frame; what it writes */
static void dlg_draw(void){
  if(!dlg_on()){ g_dlg.nreads=0; return; }
  Tex* rt0= g_nrt? g_rt[0] : NULL;
  if(g_zt && g_zt->f.depth && rt0 && rt0->w==g_zt->w && rt0->h==g_zt->h && g_zt->w>=640){ g_dlg.last_z=g_zt->gva; g_dlg.scene_w=g_zt->w; g_dlg.scene_h=g_zt->h; }
  if(rt0 && rt0!=g_dlg.last_rt0 && !g_dlg.small_seen && g_dlg.scene_w && rt0->w*4<=g_dlg.scene_w){   /* the first small pass */
    g_dlg.small_seen=1; g_dlg.frame_best=g_dlg.cand;
    for(int i=0;i<g_dlg.nreads;i++) g_dlg.frame_best=g_dlg.reads[i];   /* the target the bloom pass reads: after the post effects */
    g_dlg.frame_best_z=g_dlg.cand_z; }
  g_dlg.last_rt0=rt0;
  if(dlg_full_hdr(rt0)){
    if(!dlg_written(rt0->gva) && g_dlg.nwritten<8) g_dlg.written[g_dlg.nwritten++]=rt0->gva;
    for(int i=0;i<g_dlg.nreads;i++) if(g_dlg.reads[i]!=rt0->gva){ g_dlg.cand=g_dlg.reads[i]; g_dlg.cand_z=g_dlg.last_z; } }
  g_dlg.nreads=0; }
/* ---- jitter and motion vectors (as in the native Vulkan renderer's dlss.c): each depth-prepass draw of the scene
   (depth writes on, triangle list, no geometry/tessellation stage) has its positions captured by transform feedback;
   at the DLSS point the frame's captured draws are drawn again with this frame's positions and last frame's of the same
   draw (same vertex shader, buffers and draw parameters, the n-th such draw of the frame), depth test EQUAL against the
   scene depth, so a pixel gets the motion of the surface the game shows there. Jitter: the scene draws that write depth
   or test it EQUAL (prepass and G-buffer) move by a sub-pixel Halton(2,3) offset through the viewport */
#define DMV_BYTES (64u<<20)
#define DMV_MAX 2048
typedef struct { u64 key; u32 occ, off, verts; float vp[4], vpj[4], dr[2], po[3]; int clip; } DmvRec;
static struct { GLuint buf[2]; u32 used[2], nrec[2], cur; DmvRec rec[2][DMV_MAX];
  float jx, jy; u32 jframe; int jit_ok, jit_used, hold, misses, failed;
  GLuint prog, vao, fbo, mv; u32 mvw, mvh; GLint loc_c, loc_p; } g_dmv;
extern void* glq_alloc(size_t sz, size_t extra, void (*ex)(void*)); extern void glq_commit(void); extern int glq_active(void);
typedef void (APIENTRY* PFN_BTF)(GLenum); typedef void (APIENTRY* PFN_ETF)(void);
static PFN_BTF r_btf; static PFN_ETF r_etf;
static volatile int g_tf_missing;
static void e_tf(void* p){   /* on the GL thread, where the driver hands out the functions */
  if(!r_btf){ r_btf=(PFN_BTF)backend_gl_proc("glBeginTransformFeedback"); r_etf=(PFN_ETF)backend_gl_proc("glEndTransformFeedback"); }
  if(!r_btf || !r_etf){ g_tf_missing=1; return; }
  if(*(int*)p) r_btf(GL_TRIANGLES); else r_etf(); }
static void dmv_tf(int begin){   /* begin/end transform feedback: not in the queue's table, a custom entry on the GL thread */
  if(!glq_active()){ e_tf(&begin); return; }
  int* q=(int*)glq_alloc(sizeof(int),0,e_tf); *q=begin; glq_commit(); }
static float halton(u32 i, u32 b){ float f=1, r=0; for(;i;i/=b){ f/=(float)b; r+=f*(float)(i%b); } return r; }
static int dlg_scene_draw(void){ return dlg_on() && !g_dmv.failed && g_dlg.chosen && !g_dlg.done && g_zt && g_zt->gva==g_dlg.chosen_z; }
/* r3d_draw_gl, before apply_state: this draw's jitter */
static void dlg_jitter(u32* r){
  g_dl_jx=g_dl_jy=0;
  { static int nj=-1; if(nj<0) nj=getenv("SWR_DLSS_NO_JITTER")!=NULL; if(nj) return; }
  if(!g_dmv.jit_ok || !dlg_scene_draw()) return;
  int zw= r[0x4BA] && r[0x4B3], zeq= r[0x4B3] && cmp_func(r[0x4C3])==GL_EQUAL;
  if(!zw && !zeq) return;
  g_dl_jx=g_dmv.jx; g_dl_jy=g_dmv.jy; g_dmv.jit_used=1; }
/* r3d_draw_gl, around the draw call: capture a prepass draw's positions. 1 = capturing (end it after the draw) */
static int dlg_capture_begin(u32* r, Sh* vs, GLenum mode, int topology, int indexed, u32 first, u32 count, u32 base_vertex, u32 instances){
  if(g_tf_missing && !g_dmv.failed){ g_dmv.failed=1; LOG("dlaa (OpenGL): no transform feedback: no motion vectors\n"); }
  if(!vs->xfb || mode!=GL_TRIANGLES || topology!=4 || !dlg_scene_draw() || !(r[0x4BA] && r[0x4B3]) || ((r[0x820]|r[0x830]|r[0x840])&1)) return 0;
  u64 verts=(u64)count/3*3*instances; if(verts<3 || count%3) return 0;
  u32 c=g_dmv.cur; u64 bytes=verts*16;
  if(g_dmv.nrec[c]>=DMV_MAX || g_dmv.used[c]+bytes>DMV_BYTES) return 0;
  if(!g_dmv.buf[0]){
    glGenBuffers(2,g_dmv.buf);
    for(int i=0;i<2;i++){ glBindBuffer(GL_TRANSFORM_FEEDBACK_BUFFER,g_dmv.buf[i]); glBufferData(GL_TRANSFORM_FEEDBACK_BUFFER,DMV_BYTES,NULL,GL_DYNAMIC_COPY); }
    glBindBuffer(GL_TRANSFORM_FEEDBACK_BUFFER,0); }
  DmvRec* d=&g_dmv.rec[c][g_dmv.nrec[c]];
  u64 vb=((u64)r[0x701]<<32)|r[0x702], ib= indexed? (((u64)r[0x5F2]<<32)|r[0x5F3]) : 0;
  d->key=vs->hash ^ vb*0x9E3779B97F4A7C15ull ^ ib*0xC2B2AE3D27D4EB4Full ^ ((u64)first<<32 ^ count) ^ ((u64)base_vertex<<20) ^ ((u64)instances<<48) ^ (u64)indexed;
  d->occ=0; for(u32 i=0;i<g_dmv.nrec[c];i++) if(g_dmv.rec[c][i].key==d->key) d->occ++;
  d->off=g_dmv.used[c]; d->verts=(u32)verts;
  memcpy(d->vp,g_dl_vp,16); d->vpj[0]=g_dl_vp[0]+g_dl_jx; d->vpj[1]=g_dl_vp[1]+g_dl_jy; d->vpj[2]=g_dl_vp[2]; d->vpj[3]=g_dl_vp[3];
  memcpy(d->dr,g_dl_dr,8); memcpy(d->po,g_dl_po,12); d->clip=r[0x35F]&1;
  glBindBufferRange(GL_TRANSFORM_FEEDBACK_BUFFER,0,g_dmv.buf[c],(GLintptr)d->off,(GLsizeiptr)bytes);
  dmv_tf(1);
  g_dmv.nrec[c]++; g_dmv.used[c]+=(u32)bytes;
  return 1; }
static void dlg_capture_end(void){ dmv_tf(0); }
/* the motion-vector image for this frame (render size); 0 when there is nothing to draw */
static GLuint dlg_mv_pass(Tex* z, u32 w, u32 h){
  u32 c=g_dmv.cur, pv=c^1;
  if(g_dmv.failed || !g_dmv.nrec[c] || getenv("SWR_DLSS_NO_MV")) return 0;
  if(!g_dmv.prog){
    static const char* vs="#version 430 core\nlayout(location=0) in vec4 cur; layout(location=1) in vec4 prev; out vec4 vc; out vec4 vp;\n"
      "invariant gl_Position;\nvoid main(){ vc=cur; vp=prev; gl_Position=cur; }";
    static const char* fs="#version 430 core\nin vec4 vc; in vec4 vp; uniform vec4 vcur; uniform vec4 vprev; out vec2 mv;\n"
      "void main(){ vec2 nc=vc.xy/vc.w, np=vp.xy/vp.w; vec2 sc=vcur.xy+(nc*0.5+0.5)*vcur.zw; vec2 sp=vprev.xy+(np*0.5+0.5)*vprev.zw; mv=sp-sc; }";
    char err[512]; GLuint a=compile(GL_VERTEX_SHADER,vs,err,sizeof err), b=compile(GL_FRAGMENT_SHADER,fs,err,sizeof err);
    g_dmv.prog= a&&b? link2(a,b,0) : 0;
    if(!g_dmv.prog){ g_dmv.failed=1; LOG("dlaa (OpenGL): motion-vector program failed: no motion vectors\n"); return 0; }
    g_dmv.loc_c=glGetUniformLocation(g_dmv.prog,"vcur"); g_dmv.loc_p=glGetUniformLocation(g_dmv.prog,"vprev");
    glGenVertexArrays(1,&g_dmv.vao); glGenFramebuffers(1,&g_dmv.fbo); }
  if(g_dmv.mvw!=w || g_dmv.mvh!=h){
    if(g_dmv.mv) glDeleteTextures(1,&g_dmv.mv);
    glGenTextures(1,&g_dmv.mv); glBindTexture(GL_TEXTURE_2D,g_dmv.mv); glTexStorage2D(GL_TEXTURE_2D,1,GL_RG16F,(GLsizei)w,(GLsizei)h);
    g_dmv.mvw=w; g_dmv.mvh=h; mb_reset(); }
  glBindFramebuffer(GL_FRAMEBUFFER,g_dmv.fbo);
  glFramebufferTexture2D(GL_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,g_dmv.mv,0);
  glFramebufferTexture2D(GL_FRAMEBUFFER,GL_DEPTH_STENCIL_ATTACHMENT,GL_TEXTURE_2D,0,0);
  glFramebufferTexture2D(GL_FRAMEBUFFER,z->f.fmt==GL_DEPTH_STENCIL? GL_DEPTH_STENCIL_ATTACHMENT : GL_DEPTH_ATTACHMENT,GL_TEXTURE_2D,z->id,0);
  { GLenum b0=GL_COLOR_ATTACHMENT0; glDrawBuffers(1,&b0); }
  glDisable(GL_SCISSOR_TEST); glDisablei(GL_BLEND,0); glDisable(GL_STENCIL_TEST); glDisable(GL_CULL_FACE); glDisable(GL_FRAMEBUFFER_SRGB);
  glColorMaski(0,1,1,1,1); glViewportIndexedf(0,0,0,(float)w,(float)h);
  { float zero[4]={0,0,0,0}; glClearBufferfv(GL_COLOR,0,zero); }
  glColorMaski(0,1,1,0,0); glEnable(GL_DEPTH_TEST); glDepthFunc(GL_EQUAL); glDepthMask(GL_FALSE);
  glUseProgram(g_dmv.prog); glBindVertexArray(g_dmv.vao); glEnableVertexAttribArray(0); glEnableVertexAttribArray(1);
  u32 drawn=0; int clip=-1, po=-1;
  for(u32 i=0;i<g_dmv.nrec[c];i++){ const DmvRec* d=&g_dmv.rec[c][i]; const DmvRec* q=NULL;
    for(u32 k=0;k<g_dmv.nrec[pv] && !q;k++){ const DmvRec* e=&g_dmv.rec[pv][k]; if(e->key==d->key && e->occ==d->occ && e->verts==d->verts) q=e; }
    if(!q) continue;   /* new this frame: no previous position, zero motion */
    glBindBuffer(GL_ARRAY_BUFFER,g_dmv.buf[c]); glVertexAttribPointer(0,4,GL_FLOAT,GL_FALSE,16,(void*)(size_t)d->off);
    glBindBuffer(GL_ARRAY_BUFFER,g_dmv.buf[pv]); glVertexAttribPointer(1,4,GL_FLOAT,GL_FALSE,16,(void*)(size_t)q->off);
    glUniform4fv(g_dmv.loc_c,1,d->vp); glUniform4fv(g_dmv.loc_p,1,q->vp);
    glViewportIndexedf(0,d->vpj[0],d->vpj[1],d->vpj[2],d->vpj[3]); glDepthRangeIndexed(0,d->dr[0],d->dr[1]);
    if(p_clip && d->clip!=clip){ clip=d->clip; p_clip(0x8CA1,clip? 0x935F : 0x935E); }
    if((int)d->po[0]!=po || po){ po=(int)d->po[0]; if(po){ glEnable(GL_POLYGON_OFFSET_FILL); glPolygonOffset(d->po[1],d->po[2]); } else glDisable(GL_POLYGON_OFFSET_FILL); }
    glDrawArrays(GL_TRIANGLES,0,(GLsizei)d->verts); drawn++; }
  glDepthMask(GL_TRUE);
  /* the renderer's cached GL state is stale now: everything is set again by the next draw */
  state_dirty(); g_fb_sig_ok=0; g_clip_mode=-1; g_pipe_on=0;
  { static int said; if(said<2){ said++; LOG("dlaa (OpenGL): motion vectors from %u of %u captured draws\n",drawn,g_dmv.nrec[c]); } }
  return g_dmv.mv; }
/* r3d_draw_gl, after the draw's textures are bound: DLSS on the scene target this draw is about to read. The draw's own
   framebuffer, program and state are set again afterwards */
static int dlg_eval(void){
  Tex* t=g_dlg.need; Tex* z=g_dlg.need_z; g_dlg.need=g_dlg.need_z=NULL;
  if(!t || !z) return 0;
  u32 w=SC(t->w), h=SC(t->h);
  GLuint mv=dlg_mv_pass(z,w,h);
  dlgl_queue(t->id,z->id,mv,z->f.ifmt,w,h,g_dmv.jit_used? g_dmv.jx : 0.0f,g_dmv.jit_used? g_dmv.jy : 0.0f,g_dlg.reset);
  g_dlg.reset=0; t->wgen++; g_dlg.evals++; g_dlg.evaluated=1;
  { static int said; if(!said){ said=1; LOG("dlaa (OpenGL): scene target %llx %ux%u, depth %llx\n",(unsigned long long)t->gva,w,h,(unsigned long long)z->gva); } }
  return 1; }

/* each present */
static void dlg_frame(void){
  if(!dlg_on()) return;
  { static int started; if(!started){ started=1; dlgl_queue(0,0,0,0,0,0,0.0f,0.0f,0); } }   /* NGX up now, not at the first DLAA frame */
  if(g_dlg.small_seen && g_dlg.frame_best){ g_dlg.missing=0;
    if(g_dlg.frame_best==g_dlg.stable) g_dlg.streak=0;
    else if(!g_dlg.stable || ++g_dlg.streak>=30){ g_dlg.stable=g_dlg.frame_best; g_dlg.stable_z=g_dlg.frame_best_z; g_dlg.streak=0; g_dlg.reset=1; } }
  else if(++g_dlg.missing>=30) g_dlg.stable=0;
  g_dlg.chosen=g_dlg.stable; g_dlg.chosen_z=g_dlg.stable_z;
  g_dmv.cur^=1; g_dmv.nrec[g_dmv.cur]=0; g_dmv.used[g_dmv.cur]=0;
  { u32 i=(g_dmv.jframe++%8)+1; g_dmv.jx=halton(i,2)-0.5f; g_dmv.jy=halton(i,3)-0.5f; }
  if(g_dmv.jit_used && !g_dlg.evaluated){ g_dmv.hold=60; g_dmv.misses++; } else if(g_dmv.hold) g_dmv.hold--;   /* jittered without DLSS: that frame shook */
  g_dmv.jit_ok= g_dlg.evaluated && !g_dmv.hold; g_dmv.jit_used=0; g_dlg.evaluated=0;
  g_dlg.nwritten=g_dlg.nreads=0; g_dlg.cand=g_dlg.cand_z=0; g_dlg.frame_best=g_dlg.frame_best_z=0;
  g_dlg.small_seen=0; g_dlg.done=0; g_dlg.last_rt0=NULL; }

/* Resolution scale, downsampling and small-buffer passes: the game shrinks the scene for its bloom and glow with a few taps per
   output pixel, placed for the guest resolution. At 4x those taps meet 1 rendered pixel in 16, so small bright things
   (sparks, lamps) came out as dotted grids of glow and the lighting looked wrong (MEASURED 2026-10-22: light-res4 vs
   res1/res2). A filtered read of a scaled render target by a draw at least 2x smaller (guest sizes) gets a copy of the
   target box-averaged by 2^lv (a mip chain, read from level lv), so its taps see the averages they do at 1x. Only
   scales of 2 and more; SWR_NO_RT_PREFILTER=1 turns it off */
static u32 g_rs_mask[2];   /* pixel / vertex texture slots holding a render target stored at the resolution scale (swr_fc) */
static void rs_update(void);
static u64 st_prefilter;
static GLuint rt_prefiltered(Tex* t){
  int lv=0; for(float k=2.0f; k<=g_scale+0.01f; k*=2.0f) lv++;
  if(!lv) return 0;
  u32 W=SC(t->w), H=SC(t->h);
  if(!t->pre || t->pre_lv!=lv || t->pre_w!=W || t->pre_h!=H){
    if(t->pre) glDeleteTextures(1,&t->pre);
    glGenTextures(1,&t->pre); glBindTexture(GL_TEXTURE_2D,t->pre); glTexStorage2D(GL_TEXTURE_2D,lv+1,t->f.ifmt,W,H);
    t->pre_lv=lv; t->pre_w=W; t->pre_h=H; t->pre_wgen=~0u; }
  if(t->pre_wgen!=t->wgen){
    glCopyImageSubData(t->id,GL_TEXTURE_2D,0,0,0,0,t->pre,GL_TEXTURE_2D,0,0,0,0,(GLsizei)W,(GLsizei)H,1);
    glBindTexture(GL_TEXTURE_2D,t->pre); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_BASE_LEVEL,0); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MAX_LEVEL,lv);
    glGenerateMipmap(GL_TEXTURE_2D);
    glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_BASE_LEVEL,lv);   /* every read lands on the averaged level */
    t->pre_wgen=t->wgen; st_prefilter++; }
  return t->pre; }
static int downsample_read(const Tex* t, const ShTex* st){
  static int off=-1; if(off<0) off=getenv("SWR_NO_RT_PREFILTER")!=NULL;
  if(off || g_scale<1.99f || !t || !t->is_rt || t->target!=GL_TEXTURE_2D || t->f.depth || t->f.is_int || st->fetch_only || st->type!=1 || st->array || st->shadow) return 0;
  const Tex* o=g_rt[0]; if(!o || o==t) return 0;
  if(t->w>=2*o->w && t->h>=2*o->h) return 1;   /* shrinking it (the scene into the glow chain) */
  /* a small buffer (a glow chain, e.g. 320x180) blurred in place or spread over the screen: its taps are a
     guest texel apart, which at 4x skipped 3 texels in 4 and left a grid every 20 pixels (MEASURED: light4-fix
     profile). Glow is soft by nature, so the averaged copy loses nothing */
  return t->w<=480 && t->h<=270; }

/* build 10: dump a guest CB's floats with NaN marked, for the cube-bind probe */
static void cb_dump_log(const char* tag, int frame, u64 gva, const float* v, int n){
  char b[640]; int o=snprintf(b,sizeof b,"gpu: cube-bind %s frame %u cube %llx:",tag,frame,(unsigned long long)gva);
  for(int i=0;i<n && o<(int)sizeof b-12;i++){ float f=v[i]; o+=snprintf(b+o,sizeof b-o, f!=f? " nan" : " %.4g", f); }
  LOG("%s\n",b); }

static void bind_textures(GpuChannel* ch, int stage, Sh* s){
  u32* r=ch->r3d; u32 tcb=r[0x982];
  u64 tic_base=((u64)r[0x55D]<<32)|r[0x55E], tsc_base=((u64)r[0x557]<<32)|r[0x558];
  int mb= p_bt!=NULL, slot=(stage==0? 0 : stage==4? 1 : 2), nt=s->si.ntex; if(nt>32) nt=32;
  GLuint tids[32], sids[32];
  u32 fsmask=0;
  for(int i=0;i<nt;i++){ ShTex* st=&s->si.tex[i];
    u32 handle=sh_tex_handle(stage,tcb,st);
    u32 tic_id=handle&0xFFFFF, tsc_id=(handle>>20)&0xFFF;
    u32 tic[8], tsc[8]; gmem_read(tic_base+tic_id*32ull,tic,32); gmem_read(tsc_base+tsc_id*32ull,tsc,32);
    u64 q0=plat_ns(); Tex* t=tex_from_tic(tic); u64 q1=plat_ns(); st_tb_lookup+=q1-q0;
    /* build 10: the atmosphere effect is the game's cubemap user: when the pixel stage binds one, dump the CB slots
       its shader reads (cb4 fog color/offset/scale, cb3.d[19..21] atmosphere direction params, cb1.d[0]) once per
       frame: the veil's degenerate-input branch (zero direction -> 1/0 -> NaN cube fetch, wrong fog offsets) is
       answered or excluded at the exact draws that paint it. Cap 20 frames. */
    if(stage==4 && t && (t->target==GL_TEXTURE_CUBE_MAP || (t->view && t->view_target==GL_TEXTURE_CUBE_MAP))){
      static int cbd_fr=-1, cbd_n;
      if(cbd_fr!=g_frame && (cbd_fr<0 || (int)(g_frame-cbd_fr)>=20) && cbd_n<240){ cbd_fr=g_frame; cbd_n++;   /* build 12: spread the probe over the session (build 11 spent all 20 frames on the area-load moment, so the scan/save draws that paint the veil were never sampled) */
        static float v4[24], v3[12], v1[4];
        memset(v4,0,sizeof v4); memset(v3,0,sizeof v3); memset(v1,0,sizeof v1);
        u64 a4=g_cb.cb[4][4], a3=g_cb.cb[4][3], a1=g_cb.cb[4][1];
        u32 s4=g_cb.cbsize[4][4], s3=g_cb.cbsize[4][3], s1=g_cb.cbsize[4][1];
        if(a4 && s4>=sizeof v4) gmem_read(a4,v4,sizeof v4);   /* build 11: size-guarded. Build 10 read cb4/cb1 unguarded: a CB smaller than the dump ran past its end into pool memory, and the garbage tail slots of the Dec 10 session (denormals, 1436, 5.369e+08) were probably this overread, not game values */
        if(a3 && s3>=352) gmem_read(a3+304,v3,sizeof v3);
        if(a1 && s1>=sizeof v1) gmem_read(a1,v1,sizeof v1);
        cb_dump_log("cb4.d0-5 fog/color/scale",g_frame,t->gva,v4,24);
        cb_dump_log("cb3.d19-21 atmo-dir",g_frame,t->gva,v3,12);
        cb_dump_log("cb1.d0",g_frame,t->gva,v1,4);
        /* build 11: identify the bound cube and its sampler at the same instants. The atmosphere cube never appears in the
           decode/ppm family lines (every one of them says 2d), so the veil's texture is either a memory cube (stale-
           candidate: hash it at this very draw and compare with what was last uploaded) or RT-assembled (then: how many
           mips are real vs port-generated box-filter tails), and the TSC says which LOD the shader really samples: a
           clamp reaching past the real mips means the generated tail is what paints the veil. The Dec 2 session logged
           exactly one such cube: "cubemap 128x128 (6 layers, 8 mips) assembled from its render targets (627a50000)". */
        LOG("gpu: cube-bind ident frame %u cube %llx: %ux%u %s levels %u fmt %05x ifmt %x astc %u comp %u dec %u is_rt %d refreshes %u cbsizes %u/%u/%u\n",
            g_frame,(unsigned long long)t->gva,t->w,t->h,
            t->target==GL_TEXTURE_CUBE_MAP? "cube" : t->target==GL_TEXTURE_2D? "2d" : t->target==GL_TEXTURE_2D_ARRAY? "array" : t->target==GL_TEXTURE_3D? "3d" : t->target==GL_TEXTURE_CUBE_MAP_ARRAY? "cubearray" : "other",
            t->levels,t->fkey,t->f.ifmt,t->f.astc,t->f.compressed,t->f.dec,t->is_rt,t->dyn_refreshes,s4,s3,s1);
        if(!t->is_rt && t->size>0 && t->size<=(8u<<20)){ u64 hh=mem_hash(t->gva,t->size);
          LOG("gpu: cube-bind memcheck frame %u cube %llx: memory %s the last upload (hash %llx vs %llx)\n",g_frame,(unsigned long long)t->gva, hh==t->hash? "matches":"CHANGED (the cube was stale at this draw)",(unsigned long long)hh,(unsigned long long)t->hash); }
        if(t->is_rt) LOG("gpu: cube-bind mips frame %u cube %llx: %u of %u levels hold copied content, the rest are port-generated\n",g_frame,(unsigned long long)t->gva,t->stable,t->levels);
        LOG("gpu: cube-bind tsc frame %u cube %llx unit %d: lod clamp %.2f..%.2f mag %d min %d mip %d wrap s%d t%d r%d\n",
            g_frame,(unsigned long long)t->gva,i,(float)(tsc[2]&0xFFF)/256.f,(float)((tsc[2]>>12)&0xFFF)/256.f,tsc[1]&3,(tsc[1]>>4)&3,(tsc[1]>>6)&3,tsc[0]&7,(tsc[0]>>3)&7,(tsc[0]>>6)&7); } }

    int unit=(stage==0? 0 : stage==4? 1 : 2)*(g_gles? 16 : 32)+i; if(!mb) glActiveTexture(GL_TEXTURE0+unit);
    /* the shader's sampler type wins */
    GLenum want= st->type==2? GL_TEXTURE_3D : st->type==3? (st->array? GL_TEXTURE_CUBE_MAP_ARRAY : GL_TEXTURE_CUBE_MAP) : st->array? GL_TEXTURE_2D_ARRAY : GL_TEXTURE_2D;
    tids[i]=0;
    int sten= t && want==GL_TEXTURE_2D && ((s->si.tex_int_mask>>i)&1) && tic_stencil_read(t,tic,st->cmask);
    int ivk= (!sten && t && want==GL_TEXTURE_2D && ((s->si.tex_int_mask>>i)&1))? tic_int_read(t,tic,st->cmask) : 0;
    if(t && t->target==want && !(want==GL_TEXTURE_3D && t->zero3d && !t->is_rt && !t->gpu_written)){ if(t->is_rt) dlg_read(t); GLuint use= sten? stencil_view(t) : ivk? int_view(t,ivk) : t->id;
      if(want==GL_TEXTURE_2D && downsample_read(t,st)){ u64 z0=plat_ns(); GLuint pf=rt_prefiltered(t); st_tb_pre+=plat_ns()-z0; if(pf) use=pf; }
      { static int dbg=-1; if(dbg<0) dbg=getenv("SWR_PREFILTER_DEBUG")!=NULL;
        if(dbg && t->is_rt && g_rt[0] && g_rt[0]!=t && (t->w>g_rt[0]->w || t->h>g_rt[0]->h)){ static u64 seen[64]; static int ns; u64 k=((u64)t->w<<48)^((u64)t->h<<32)^((u64)g_rt[0]->w<<16)^g_rt[0]->h^((u64)st->fetch_only<<63)^((u64)stage<<60);
          int f=0; for(int q=0;q<ns;q++) if(seen[q]==k) f=1;
          if(!f && ns<64){ seen[ns++]=k; LOG("prefilter: stage %d reads rt %ux%u fmt %x into %ux%u: fetch_only %d type %d array %d shadow %d int %d -> %s\n",stage,t->w,t->h,t->f.ifmt,g_rt[0]->w,g_rt[0]->h,st->fetch_only,st->type,st->array,st->shadow,t->f.is_int,use!=t->id? "PREFILTERED" : "as is"); } } }
      if((stage==4 || stage==0) && want==GL_TEXTURE_2D && t->is_rt && (use==t->id || (sten && use==t->sview) || (ivk && use==t->iview))) fsmask|=1u<<i;
      if(mb) tids[i]=use; else glBindTexture(want,use); if(t->is_rt) st_tex_rt++; else st_tex_ok++;
      if(want==GL_TEXTURE_3D){ static u64 seen3[16]; static int n3; int k=0; for(;k<n3;k++) if(seen3[k]==t->gva) break;
        if(k==n3 && n3<16){ seen3[n3++]=t->gva; LOG("gpu: 3D texture %ux%ux%u at %llx %s\n",t->w,t->h,t->d,(unsigned long long)t->gva,t->is_rt? "rendered by the GPU (3D render target)" : "read from memory (has data)"); } } }
    else if(want==GL_TEXTURE_3D){ /* 3D LUT with no data (its writer isn't emulated yet): hand out a neutral table instead of black */
      /* identity table at the LUT's size. an sRGB->linear curve is the theoretically right thing for float
         LUTs but compared to real hw it came out much too dark; identity is close. SWR_LUT_LINEAR=1 for the curve */
      int lin_out= 0;
      static int force_lin=-1; if(force_lin<0) force_lin=getenv("SWR_LUT_LINEAR")!=NULL;
      if(force_lin && t && (t->f.ifmt==GL_R11F_G11F_B10F || t->f.ifmt==GL_RGBA16F || t->f.ifmt==GL_RGBA32F)) lin_out=1;
      /* must match the LUT's real size: the shader samples texel centers (c*(N-1)+0.5)/N, so a 32^3 read as 8^3
         lifts black to ~6% gray */
      int NN= t && t->w>=2 && t->w<=64 && t->w==t->h && t->d==t->w? (int)t->w : 32;
      /* a volume that is not a cube is not a colour table: Metroid Prime 4's 88x51x64 RGBA16F froxel grid (volumetric
         fog and light, filled each frame by a compute shader with image stores) read as an identity table gave every
         lit material coordinate colours (the neon arm cannon, green/orange gradients over the scene). Such a volume gets
         one voxel of (0,0,0,1): no in-scattered light, full transmittance, i.e. no fog */
      int fog_vol= t && !(t->w==t->h && t->d==t->w); if(fog_vol){ NN=1; lin_out=0; }
      static GLuint lut_tex[65][2]; GLuint* lt=&lut_tex[NN][lin_out];
      if(!*lt){ const int N=NN; float* px=malloc((size_t)N*N*N*4*4);
        for(int z=0;z<N;z++) for(int y=0;y<N;y++) for(int x=0;x<N;x++){ float* q=px+((size_t)(z*N+y)*N+x)*4; int c3[3]={x,y,z};
          for(int k=0;k<3;k++){ float v= N>1? (float)c3[k]/(float)(N-1) : 0.f; if(lin_out) v= v<=0.04045f? v/12.92f : powf((v+0.055f)/1.055f,2.4f); q[k]=v; } q[3]=1.f; }
        glGenTextures(1,lt); glBindTexture(GL_TEXTURE_3D,*lt); glTexStorage3D(GL_TEXTURE_3D,1,GL_RGBA16F,N,N,N); glTexParameteri(GL_TEXTURE_3D,GL_TEXTURE_MAX_LEVEL,0);
        glPixelStorei(GL_UNPACK_ALIGNMENT,1); glPixelStorei(GL_UNPACK_ROW_LENGTH,0);
        glTexSubImage3D(GL_TEXTURE_3D,0,0,0,0,N,N,N,GL_RGBA,GL_FLOAT,px); free(px); }
      if(mb) tids[i]=*lt; else glBindTexture(GL_TEXTURE_3D,*lt); st_tex_mismatch++;
      { static u64 seenz[8]; static int nz; int k=0; u64 g= t? t->gva : 0; for(;k<nz;k++) if(seenz[k]==g) break;
        if(k==nz && nz<8){ seenz[nz++]=g; LOG("gpu: 3D texture (color LUT) %ux%ux%u at %llx (fmt %x) has no data: using a %s LUT (SWR_LUT_LINEAR=1: sRGB->linear)\n",
            t? t->w:0,t? t->h:0,t? t->d:0,(unsigned long long)g,t? t->fkey:0,fog_vol? "neutral volume (0,0,0,1) instead of a" : lin_out? "neutral sRGB->linear" : "identity"); } } }
    else if(t && tex_view(t,want)){ GLuint v=t->view; if(mb) tids[i]=v; else glBindTexture(want,v); }
    else if(!t && st->bindless && !st->shadow && want==GL_TEXTURE_2D && !((s->si.tex_int_mask>>i)&1) && !(tic[0]|tic[1]|tic[2]|tic[3]|tic[4]|tic[5]|tic[6]|tic[7])){
      GLuint z=white_tex(); if(mb) tids[i]=z; else glBindTexture(want,z); st_tex_null++;
      static int said; if(said<4){ said++; LOG("gpu: shader %016llx slot %d: bindless handle resolves to an empty TIC (per-light index not known here): reads white\n",(unsigned long long)s->hash,i); } }
    else if(!t && null_tex(want)){ GLuint z=null_tex(want); if(mb) tids[i]=z; else glBindTexture(want,z); st_tex_null++; }
    else { if(!mb) glBindTexture(want,0); if(!t) st_tex_null++; else { st_tex_mismatch++;
        { static u64 mseen[64]; static int nm; u64 key=(unsigned long long)s->hash*31+(unsigned long long)i*7+(unsigned long long)want+(unsigned long long)t->w*131+(unsigned long long)t->h*17+(unsigned long long)t->d;
          int mi=0; for(;mi<nm;mi++) if(mseen[mi]==key) break;
          if(mi==nm && nm<64){ mseen[nm++]=key; LOG("gpu: texture %ux%ux%u TIC type %u does not match the shader sampler (wants %x, has %x): shader %016llx slot %d (deduped per shader+slot+shape, 64 cap; build 34: this was burning a 6-line cap on the first six, the cutscene flicker's real culprits stayed unnamed)\n",t->w,t->h,t->d,(tic[4]>>23)&0xF,want,t->target,(unsigned long long)s->hash,i); } } } }
    /* sRGB storage read through a non-sRGB TIC returns raw values on hw */
    /* sRGB storage read through a non-sRGB TIC returns raw values on hw. in GL the sampler's SRGB_DECODE wins
       over the texture's, so it's a sampler flag (tsc[7] bit 31) */
    int srgb_raw= t && t->f.ifmt==GL_SRGB8_ALPHA8 && !((tic[4]>>22)&1);
    /* compare mode from the shader's sampler type; a non-shadow sampler with compare on reads 0 in GL */
    if(st->shadow){ if(!((tsc[0]>>9)&1)){ tsc[0]|=1u<<9; tsc[0]=(tsc[0]&~(7u<<10))|(3u<<10); } } else tsc[0]&=~(1u<<9);
    if(t && (t->f.is_int || sten || ivk)) tsc[1]=(tsc[1]&~0xF3u)|0x51u;   /* int textures must be NEAREST, LINEAR makes them incomplete */
    if(srgb_raw) tsc[7]|=0x80000000u;
    /* TIC word 7 bits 0-3: the lowest mip level that holds data. Prime 4 streams a texture's large mips in after it is in
       use and marks them missing until then (1 on a 13-level 1024x4096 atlas for the first frames after a spawn); the
       hardware never samples below it. Ignored, mip 0's memory (still old data) showed as magenta speckle on the floor
       and Samus's suit for half a second at every spawn. Applied as the sampler's minimum LOD, relative to the level the
       GL texture starts at (async ASTC levels). SWR_NO_TIC_MINMIP=1: off */
    /* the lowest resident mip going down means the game has just streamed the larger ones in: check the memory now
       instead of at the next polled check (seconds later for a long-stable texture, which showed mip 0's old data as
       speckle on tree trunks until then) */
    if(t && !t->is_rt && !t->gpu_written){ u32 rm=(tic[7]&0xF)+1; if(t->rmin_seen && rm<t->rmin_seen && !getenv_cached_rminchk()){ u64 hh=mem_hash(t->gva,t->size);
        if(hh!=t->hash){ t->hash=hh; tex_upload(t); t->stable=0; t->frame_checked=g_frame; static int said; if(said<4){ said++; LOG("gpu: texture %ux%u at %llx: more mip levels resident (TIC), reloaded\n",t->w,t->h,(unsigned long long)t->gva); } } }
      t->rmin_seen=rm; }
    { static int off=-1; if(off<0) off=getenv("SWR_NO_TIC_MINMIP")!=NULL; u32 rmin=tic[7]&0xF;
      if(!off && t && rmin && !t->is_rt && rmin<t->levels){ int b= t->apend? t->abase : 0; if((int)rmin>b){ u32 want=(u32)((int)rmin-b)<<8; if((tsc[2]&0xFFF)<want) tsc[2]=(tsc[2]&~0xFFFu)|want; } }
      /* A chain drawn a level at a time reads only the level above: the TIC's resident range says which (Prime 4's 1024x512
         bloom/exposure pyramid: 0-0, 1-1, 2-2...). Without this the size of the target picked the level being drawn, whose
         own copy from the last frame was black, so the whole chain stayed black and glass refraction read black from it */
      if(!off && t && t->is_rt && t->levels>1){ u32 rmax=(tic[7]>>4)&0xF; if(rmin>=t->levels) rmin=t->levels-1; if(rmax>=t->levels) rmax=t->levels-1; if(rmax<rmin) rmax=rmin;
        u32 lo=rmin<<8, hi=rmax<<8; if((tsc[2]&0xFFF)<lo) tsc[2]=(tsc[2]&~0xFFFu)|lo; if(((tsc[2]>>12)&0xFFF)>hi) tsc[2]=(tsc[2]&~0xFFF000u)|(hi<<12); } }
    { static u64 sseen[24]; static int ns2; if((st->shadow||(t&&t->is_rt))&&ns2<24){ u64 key=((u64)(t?t->gva:0)<<8)|((u64)(tic[7]&0xF)<<4)|(u64)((tic[7]>>4)&0xF); int k=0; for(;k<ns2;k++) if(sseen[k]==key) break; if(k==ns2){ sseen[ns2++]=key; LOG("gpu: %s sampler bind: tex %ux%u lv%u rt=%d tic7=%x rmin=%u rmax=%u tsc-lod %.2f..%.2f compare=%d filt=%x\n", st->shadow?"shadow/compare":"rt-chain", t?t->w:0,t?t->h:0,t?t->levels:0,(t&&t->is_rt)?1:0,(u32)tic[7],(u32)(tic[7]&0xF),(u32)((tic[7]>>4)&0xF),(float)(tsc[2]&0xFFF)/256.f,(float)((tsc[2]>>12)&0xFFF)/256.f,(int)((tsc[0]>>9)&1),(u32)(tsc[1]&0x3F)); } } }   /* build 32: the TIC word-7 rmin/rmax clamp decides which mip levels a sampler may read; this is the receipt for the pixelated-shadows / wrong-levels report */
    u64 q2=plat_ns(); st_tb_rest+=q2-q1; if(mb) sids[i]=sampler_get(tsc); else glBindSampler(unit,sampler_get(tsc)); st_tb_samp+=plat_ns()-q2;
    /* TIC swizzle */
    if(t && (t->target==want || (t->view && t->view_target==want))){ static const GLint sw[8]={GL_ZERO,GL_ZERO,GL_RED,GL_GREEN,GL_BLUE,GL_ALPHA,GL_ONE,GL_ONE};
      GLint m[4]={sw[(tic[0]>>19)&7],sw[(tic[0]>>22)&7],sw[(tic[0]>>25)&7],sw[(tic[0]>>28)&7]};
      /* RTs: only apply swizzles with constant 0/1 (e.g. an R8 HUD mask read as 1,1,1,R). pure reorders are
         left alone since the RT format already has the host order */
      /* RTs: the TIC swizzle is in memory component order but the GL texture is in logical order, so only RTs
         stored BGRA (A8R8G8B8 / X8R8G8B8) need R/B swapped. SMO reads its light buffer as GBAR and R8 masks as RRRR */
      if(t->is_rt && !getenv_cached_rtswz()){ u32 rf=t->fkey&0xFF; int bgra= rf==0xCF || rf==0xD0 || rf==0xE6 || rf==0xE7;
        if(bgra) for(int k=0;k<4;k++){ if(m[k]==GL_RED) m[k]=GL_BLUE; else if(m[k]==GL_BLUE) m[k]=GL_RED; } }
      else if(t->is_rt){ int hc=0; for(int k=0;k<4;k++) if(m[k]==GL_ZERO||m[k]==GL_ONE) hc=1;
        if(!hc){ m[0]=GL_RED; m[1]=GL_GREEN; m[2]=GL_BLUE; m[3]=GL_ALPHA; } }
      if(t->f.depth){ m[0]=GL_RED; m[1]=GL_RED; m[2]=GL_RED; m[3]=GL_RED; }
      int isv= t->target!=want; GLint* cur= isv? t->vswz : t->swz; GLuint tid= isv? t->view : t->id;
      if(memcmp(cur,m,sizeof m)){ memcpy(cur,m,sizeof m); if(mb) glBindTexture(want,tid); /* use the scratch unit */ else glBindTexture(want,tid); glTexParameteriv(want,GL_TEXTURE_SWIZZLE_RGBA,m); } }
  }
  if((stage==4 || stage==0) && g_scale!=1.0f){ u32* m=&g_rs_mask[stage==4? 0 : 1]; if(fsmask!=*m){ *m=fsmask; rs_update(); } }
  u64 q9=plat_ns();
  if(mb && nt>0){ int base=slot*32;
    if(g_tb_ok[slot] && g_tb_n[slot]==nt && !memcmp(g_tb_last[slot],tids,(size_t)nt*4) && !memcmp(g_sb_last[slot],sids,(size_t)nt*4)){ st_tb_skip++; return; }
    if(!g_tb_ok[slot] || g_tb_n[slot]!=nt || memcmp(g_tb_last[slot],tids,(size_t)nt*4)) p_bt(base,nt,tids);
    if(!g_tb_ok[slot] || g_tb_n[slot]!=nt || memcmp(g_sb_last[slot],sids,(size_t)nt*4)) p_bs(base,nt,sids);
    memcpy(g_tb_last[slot],tids,(size_t)nt*4); memcpy(g_sb_last[slot],sids,(size_t)nt*4); g_tb_n[slot]=nt; g_tb_ok[slot]=1; }
  st_tb_bind+=plat_ns()-q9; }

static u8* g_stage_buf; static size_t g_stage_cap;
/* buffer cache keyed by guest range, validated once per submit */
u32 g_submit_epoch;
typedef struct VbC { u64 start, len, hash, cpu, write_gen; u32 epoch, used; GLuint id; struct VbC* next; u32 stable, chk_epoch; int dirty; u32 csseen; u64 shash; u32 schk; } VbC;
/* 64K blocks (by gpu va, hashed) that got compute output, with a generation. a cached buffer on one of them
   gets reread. avoids walking the whole cache on every compute result */
static u32 g_csblk[65536], g_csgen;

static int cs_blk_dirty(u64 a, u64 n, u32 seen){ if(g_csgen==seen) return 0; for(u64 b=a>>16, e=(a+n-1)>>16; b<=e; b++) if(g_csblk[b&0xFFFF]>seen) return 1; return 0; }
static VbC* vbc[2048];
/* write-watch generation per 64K block; untouched ranges skip the reread/hash */
static u32* g_cgen; static int g_ww=-1; static u64 st_ww_skip; static int g_va_inval;
static void ww_touch(u64 cpu);

static void ww_mark(u64 off){ if(off<AS_SIZE) g_cgen[off>>16]=g_submit_epoch; }

static void ww_poll(void){
  if(!g_ww) return;
  if(g_ww<0){ g_ww= g_ww_ok? 1 : 0; if(g_ww){ g_cgen=calloc((size_t)(AS_SIZE>>16),4); if(!g_cgen) g_ww=0; else { extern void (*g_ww_touch)(u64); g_ww_touch=ww_touch; } } if(!g_ww) return; LOG("gpu: write tracking active (unchanged buffers are not re-read)\n"); }
  if(plat_ww_collect(g_mem,AS_SIZE,ww_mark)){ g_ww=0; LOG("gpu: write watch not available\n"); } }

static void ww_touch(u64 cpu){ if(g_cgen && cpu<AS_SIZE) g_cgen[cpu>>16]=g_submit_epoch+1; }

static int ww_dirty(u64 ga, u64 len, u32 since){
  for(u64 c=ga>>16, e=(ga+len-1)>>16; c<=e; c++) if(g_cgen[c]>since) return 1;
  return 0; }
void cs_mem_need(u64 a, u64 n); extern volatile int g_cs_any;

/* cheap check for big ranges: first/last 64 bytes + 62 spread out 32-byte blocks (~2K read). good at catching
   a new level loaded over old data, not small edits; the full check handles those */
static u64 sample_hash(u64 gva, u64 len){
  u8 tmp[2048+128]; u32 n=0;
  if(len<=sizeof tmp){ gmem_read(gva,tmp,len); return fast_hash(tmp,len,7); }
  gmem_read(gva,tmp,64); n=64; gmem_read(gva+len-64,tmp+n,64); n+=64;
  u64 step=(len-32)/62; for(int i=0;i<62;i++){ gmem_read(gva+(u64)i*step,tmp+n,32); n+=32; }
  return fast_hash(tmp,n,7); }
static int g_nosample=-1;
/* range fully inside a compute result that hasn't landed in guest memory yet: copy GPU->GPU instead of
   waiting, reading back and reuploading (SMO particles hit this every frame) */
static int cs_gpu_src(u64 a, u64 n, GLuint* buf, u32* off);
static u64 st_cs_gpucopy, st_cs_sync, st_cs_sync_ns;

static GLuint buf_cached(GLenum target, u64 start, u64 len){
  if(g_cs_any){ GLuint sb; u32 so;
    if(cs_gpu_src(start,len,&sb,&so)){
      u32 k=(u32)((start>>6)^(start>>20)^len)&2047;
      VbC* e=vbc[k]; for(;e;e=e->next) if(e->start==start && e->len==len) break;
      if(!e){ e=calloc(1,sizeof *e); e->start=start; e->len=len; glGenBuffers(1,&e->id); e->next=vbc[k]; vbc[k]=e; }
      glBindBuffer(GL_COPY_WRITE_BUFFER,e->id); glBufferData(GL_COPY_WRITE_BUFFER,(GLsizeiptr)len,NULL,GL_STATIC_DRAW);
      glBindBuffer(GL_COPY_READ_BUFFER,sb); glCopyBufferSubData(GL_COPY_READ_BUFFER,GL_COPY_WRITE_BUFFER,so,0,(GLsizeiptr)len);
      /* the CPU-side copy lands later (cs_apply marks the block); the reread then finds identical data */
      e->hash=~0ull; e->stable=0; e->epoch=g_submit_epoch; e->chk_epoch=g_submit_epoch; e->csseen=g_csgen; e->cpu=0;
      st_cs_gpucopy++; { static int said; if(!said){ said=1; LOG("gpu: compute results reused on the GPU (no wait for the readback)\n"); } }
      glBindBuffer(target,e->id); return e->id; }
    cs_mem_need(start,len); }
  u32 k=(u32)((start>>6)^(start>>20)^len)&2047;
  VbC* e=vbc[k]; for(;e;e=e->next) if(e->start==start && e->len==len) break;
  if(e && e->csseen!=g_csgen){ if(cs_blk_dirty(start,len,e->csseen)){ e->epoch=0; e->chk_epoch=g_submit_epoch-100000u; e->stable=0; } e->csseen=g_csgen; }   /* written by a compute, reread */
  extern u64 g_gw_gen; extern int gpu_mem_dirty_since(u64,u64,u64);
  if(e && gpu_mem_dirty_since(e->write_gen,start,len)){
    e->epoch=0; e->chk_epoch=g_submit_epoch-100000u; e->stable=0;
  }
  /* Small vertex/index streams include full-screen postprocessing quads.
     CPU writes are not tracked by the GPU write log; validate their bytes
     even when a command submission or write-watch page stays unchanged. */
  if(e && len>4096 && e->epoch==g_submit_epoch){ glBindBuffer(target,e->id); return e->id; }
  /* nobody touched it since last time (still rechecked every 240 submits) */
  if(e && len>4096 && g_ww>0 && e->cpu && g_submit_epoch-e->chk_epoch<240 && gmmu_translate(start)==e->cpu && !ww_dirty(e->cpu,len,e->chk_epoch)){
    e->epoch=g_submit_epoch; st_ww_skip++; glBindBuffer(target,e->id); return e->id; }
  /* big buffers that never changed (static geometry): check every 8 submits */
  if(e && len>4096 && g_ww<=0 && e->stable>=16 && len>=(64u<<10) && g_submit_epoch-e->chk_epoch<8){ e->epoch=g_submit_epoch; glBindBuffer(target,e->id); return e->id; }
  if(e && len>4096 && g_ww<=0 && e->stable>=32 && len<(64u<<10) && g_submit_epoch-e->chk_epoch<4){ e->epoch=g_submit_epoch; glBindBuffer(target,e->id); return e->id; }
  /* long-stable buffers: full check every 64/240 submits, sampled every 4 in between.
     no write tracking on Proton/Linux, without this the Deck hashed ~9 MB of vertices a frame */
  if(g_nosample<0) g_nosample=getenv("SWR_NO_SAMPLE_CHECK")!=NULL;
  if(e && len>4096 && g_ww<=0 && !g_nosample && e->stable>=64 && len>=4096 && g_submit_epoch-e->chk_epoch<(e->stable>=256? 240u : 64u)){
    if(g_submit_epoch-e->schk<4){ e->epoch=g_submit_epoch; glBindBuffer(target,e->id); return e->id; }
    u64 sh=sample_hash(start,len); e->schk=g_submit_epoch; st_vb_hashed+=2048;
    if(sh==e->shash){ e->epoch=g_submit_epoch; glBindBuffer(target,e->id); return e->id; } }
  u8* src=gmem_ptr(start,len); u64 cpu= src? (u64)(src-g_mem) : 0;
  if(!src){ if(g_stage_cap<len){ u8* nb=realloc(g_stage_buf,len); if(!nb) return 0; g_stage_buf=nb; g_stage_cap=len; } gmem_read(start,g_stage_buf,len); src=g_stage_buf; }
  u64 h=fast_hash(src,len,0); st_vb_hashed+=len;
  int fresh=!e;
  if(!e){ e=calloc(1,sizeof *e); e->start=start; e->len=len; e->csseen=g_csgen; glGenBuffers(1,&e->id); e->next=vbc[k]; vbc[k]=e; e->hash=h^1; }
  { /* SWR_TRACE_VB=frame: every upload during frames [frame, frame+3) to vb_trace.txt: kind, address, size, new or changed */
    static int at=-2; static FILE* tf; if(at==-2){ const char* v=getenv("SWR_TRACE_VB"); at= v? atoi(v) : -1; }
    if(at>=0 && e->hash!=h && g_frame>=(u32)at && g_frame<(u32)at+3){ if(!tf) tf=fopen("vb_trace.txt","w");
      if(tf) fprintf(tf,"%u %s %llx %llu %s\n",g_frame,target==GL_ELEMENT_ARRAY_BUFFER? "index" : target==GL_SHADER_STORAGE_BUFFER? "ssbo" : "vertex",(unsigned long long)start,(unsigned long long)len,fresh? "new" : "changed"); } }
  glBindBuffer(target,e->id);
  /* 2026-10-23: orphaning rewritten buffers and uploading them as STREAM_DRAW measured no gain at a 240 cap (worse
     seconds under 170): the per-draw driver stall in heavy rooms is not this upload */
  if(e->hash!=h){ e->hash=h; glBufferData(target,(GLsizeiptr)len,src,GL_STATIC_DRAW); st_vb_up+=len; e->stable=0; } else if(e->stable<100000) e->stable++;
  if(e->stable>=63 && len>=4096){ e->shash=sample_hash(start,len); e->schk=g_submit_epoch; }
  e->write_gen=g_gw_gen;
  e->cpu=cpu; e->epoch=g_submit_epoch; e->chk_epoch=g_submit_epoch; return e->id; }
/* ============================================================ F5 frame trace */
static int g_tr_arm, g_tr_on, g_tr_n, g_tr_img; static FILE* g_tr;
static Tex* g_tr_tex[2048]; static int g_tr_ntex;
static u64 g_tr_sh[1024]; static int g_tr_nsh;
static GLuint g_tr_fb, g_tr_tx;
#define TRW 256
#define TRH 144

static void trace_note(const char* fmt, ...){ if(!g_tr_on || !g_tr) return; va_list ap; va_start(ap,fmt); vfprintf(g_tr,fmt,ap); va_end(ap); }

void gpu_gl_note_compute(void){ }

void gpu_gl_trace(const char* s){ trace_note("%s",s); }

/* color | alpha side by side, row 0 at the top */
static void tr_save(const char* path, const u8* rgba, u32 w, u32 h){
  FILE* f=fopen(path,"wb"); if(!f) return; fprintf(f,"P6\n%u %u\n255\n",w*2,h);
  u8* row=malloc((size_t)w*6);
  for(u32 y=0;y<h;y++){ const u8* q=rgba+(size_t)y*w*4;
    for(u32 x=0;x<w;x++){ row[x*3]=q[x*4]; row[x*3+1]=q[x*4+1]; row[x*3+2]=q[x*4+2]; u8 a=q[x*4+3]; row[(w+x)*3]=a; row[(w+x)*3+1]=a; row[(w+x)*3+2]=a; }
    fwrite(row,1,(size_t)w*6,f); }
  free(row); fclose(f); }

static void tr_thumb(Tex* t, char* out){ state_dirty();
  strcpy(out,"-"); if(!t || t->f.depth || t->f.is_int || g_tr_img>=2500) return;
  if(!g_tr_fb){ glGenFramebuffers(1,&g_tr_fb); glGenTextures(1,&g_tr_tx); glBindTexture(GL_TEXTURE_2D,g_tr_tx); glTexStorage2D(GL_TEXTURE_2D,1,GL_RGBA8,TRW,TRH); }
  GLboolean sc=glIsEnabled(GL_SCISSOR_TEST), sr=glIsEnabled(GL_FRAMEBUFFER_SRGB);
  glDisable(GL_SCISSOR_TEST); glDisable(GL_FRAMEBUFFER_SRGB); glColorMaski(0,1,1,1,1);
  glBindFramebuffer(GL_READ_FRAMEBUFFER,g_rfbo); glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,t->id,0); glReadBuffer(GL_COLOR_ATTACHMENT0);
  glBindFramebuffer(GL_DRAW_FRAMEBUFFER,g_tr_fb); glFramebufferTexture2D(GL_DRAW_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,g_tr_tx,0); { GLenum b=GL_COLOR_ATTACHMENT0; glDrawBuffers(1,&b); }
  glBlitFramebuffer(0,0,(GLint)SC(t->w),(GLint)SC(t->h),0,0,TRW,TRH,GL_COLOR_BUFFER_BIT,GL_LINEAR);
  static u8 px[TRW*TRH*4];
  glBindFramebuffer(GL_READ_FRAMEBUFFER,g_tr_fb); glReadBuffer(GL_COLOR_ATTACHMENT0); glPixelStorei(GL_PACK_ALIGNMENT,1); glReadPixels(0,0,TRW,TRH,GL_RGBA,GL_UNSIGNED_BYTE,px);
  glBindFramebuffer(GL_FRAMEBUFFER,g_fbo); if(sc) glEnable(GL_SCISSOR_TEST); if(sr) glEnable(GL_FRAMEBUFFER_SRGB);
  u64 h=fast_hash(px,sizeof px,0); if(h==t->tr_last){ strcpy(out,"(no change)"); return; }
  t->tr_last=h; char p[128]; snprintf(p,sizeof p,"captures/traces/d%04d.ppm",g_tr_n); tr_save(p,px,TRW,TRH); g_tr_img++; snprintf(out,32,"d%04d.ppm",g_tr_n); }

static int tr_tex_id(Tex* t){ if(!t) return -1; for(int i=0;i<g_tr_ntex;i++) if(g_tr_tex[i]==t) return i; if(g_tr_ntex<2048){ g_tr_tex[g_tr_ntex]=t; return g_tr_ntex++; } return -1; }

static void tr_shader(u64 addr, Sh* sh, int stage){
  if(!sh) return; for(int i=0;i<g_tr_nsh;i++) if(g_tr_sh[i]==sh->hash) return; if(g_tr_nsh>=1024) return; g_tr_sh[g_tr_nsh++]=sh->hash;
  u8* b=malloc(0x8000); gmem_read(addr,b,0x8000); char p[128];
  snprintf(p,sizeof p,"captures/traces/sh_%016llx_%s.bin",(unsigned long long)sh->hash,stage==ST_VS?"vs":"fs"); FILE* f=fopen(p,"wb"); if(f){ fwrite(b,1,0x8000,f); fclose(f); }
  ShaderInfo si; memset(&si,0,sizeof si); si.attr_int_mask=sh->si.attr_int_mask; si.attr_sint_mask=sh->si.attr_sint_mask; char* g=shader_to_glsl(b,0x8000,stage,&si);
  if(g){ snprintf(p,sizeof p,"captures/traces/sh_%016llx_%s.glsl",(unsigned long long)sh->hash,stage==ST_VS?"vs":"fs"); f=fopen(p,"wb"); if(f){ fputs(g,f); fclose(f); } free(g); }
  free(b);
  trace_note("  shader %016llx %s: %d untranslated%s%s, failed=%d\n",(unsigned long long)sh->hash,stage==ST_VS?"vs":"fs",sh->si.unsupported,sh->si.unsupported?" first: ":"",sh->si.first_unsupported,sh->failed); }

static void tr_textures(GpuChannel* ch, int stage, Sh* sh){
  u32* r=ch->r3d; u32 tcb=r[0x982];
  u64 tic_base=((u64)r[0x55D]<<32)|r[0x55E], tsc_base=((u64)r[0x557]<<32)|r[0x558];
  for(int i=0;i<sh->si.ntex;i++){ ShTex* st=&sh->si.tex[i];
    u32 handle=sh_tex_handle(stage,tcb,st);
    u32 tic[8], tsc[8]; gmem_read(tic_base+(handle&0xFFFFF)*32ull,tic,32); gmem_read(tsc_base+((handle>>20)&0xFFF)*32ull,tsc,32);
    Tex* t=tex_from_tic(tic);
    trace_note("  %s tex%d: sampler type%u%s%s  tic fmt=%05x %ux%ux%u type=%u levels=%u srgb=%u addr=%llx swz=%03x -> %s #%d %ux%u  tsc %08x %08x %08x  tic3..7 %08x %08x %08x %08x %08x\n",stage==0?"vs":"fs",i,
      st->type,st->array?" array":"",st->shadow?" shadow":"",tic[0]&0x7FFFF,(tic[4]&0xFFFF)+1,(tic[5]&0xFFFF)+1,((tic[5]>>16)&0x3FFF)+1,(tic[4]>>23)&0xF,((tic[3]>>28)&0xF)+1,(tic[4]>>22)&1,
      (unsigned long long)(((u64)(tic[2]&0xFFFF)<<32)|tic[1]),(tic[0]>>19)&0xFFF,t? (t->is_rt? "RT" : "tex") : "NULL",tr_tex_id(t),t?t->w:0,t?t->h:0,tsc[0],tsc[1],tsc[2],tic[3],tic[4],tic[5],tic[6],tic[7]); } }

static void tr_draw(GpuChannel* ch, Sh* vs, Sh* fs, u64 vsa, u64 fsa, int indexed, u32 topology, u32 count, u32 instances){
  if(!g_tr_on || g_tr_n>=6000) return; u32* r=ch->r3d; g_tr_n++;
  float vt[6]; memcpy(vt,&r[0x280],24); float ref; memcpy(&ref,&r[0x4C4],4);
  trace_note("#%d DRAW vs=%016llx fs=%016llx count=%u inst=%u topo=%u idx=%d\n",g_tr_n,(unsigned long long)vs->hash,(unsigned long long)fs->hash,count,instances,topology,indexed);
  for(int i=0;i<g_nrt;i++) if(g_rt[i]) trace_note("  rt%d %llx %ux%u fmt=%x%s\n",i,(unsigned long long)g_rt[i]->gva,g_rt[i]->w,g_rt[i]->h,g_rt[i]->fkey,
      g_rt[i]->vol? (g_fb_lay[i]==-1? " (volume: all layers)" : " (volume: one layer)") : "");
  if(g_zt){ float dn,df; memcpy(&dn,&r[0x302],4); memcpy(&df,&r[0x303],4);
    trace_note("  z %llx %ux%u fmt=%x test=%u func=%x write=%u stencil=%u zscale=%.9g ztrans=%.9g range=%.9g..%.9g mode=%u\n",(unsigned long long)g_zt->gva,g_zt->w,g_zt->h,g_zt->fkey,r[0x4B3],r[0x4C3],r[0x4BA],r[0x4E0],vt[2],vt[5],dn,df,r[0x35F]&1); }
  trace_note("  blend en=%u,%u indep=%u common[sep=%u eq=%x src=%x dst=%x eqa=%x srca=%x dsta=%x] ind0[%x %x %x %x %x %x %x] mask=%x/%x common=%u srgb=%u alphatest=%u f=%x ref=%.3f cull=%u/%x vp(%.0f,%.0f,%.0f,%.0f) origin=%x yctl=%x vpctl=%x\n",
    r[0x4D8],r[0x4D9],r[0x4B9],r[0x4CF],r[0x4D0],r[0x4D1],r[0x4D2],r[0x4D3],r[0x4D4],r[0x4D6],r[0x780],r[0x781],r[0x782],r[0x783],r[0x784],r[0x785],r[0x786],r[0x680],r[0x681],r[0x3E4],r[0x4B8],r[0x4BB],r[0x4C5],ref,r[0x646],r[0x648],vt[0],vt[1],vt[3],vt[4],r[0x4EB],r[0x5E4],r[0x35F]);
  tr_shader(vsa,vs,ST_VS); if(fsa) tr_shader(fsa,fs,ST_FS);
  tr_textures(ch,0,vs); if(fsa) tr_textures(ch,4,fs);
  { static int all=-1; if(all<0) all=getenv("SWR_TRACE_CB_ALL")!=NULL;   /* test only: constants of every draw (camera matrices) */
  if(count<=6 || all){ /* fullscreen passes (tonemap, fog, lighting): dump their constants */
    int nv= all? 32 : 16;
    for(int st=0;st<2;st++){ Sh* sh= st? fs : vs; int stg= st? 4 : 0; if(!sh || (st && !fsa)) continue;
      for(int ci=0;ci<18;ci++) if(sh->si.cbuf_mask&(1u<<ci)){ u64 ca=g_cb.cb[stg][ci]; if(!ca) continue; float v[128]; gmem_read(ca,v,sizeof v);
        trace_note("  %s cb%d @%llx:",st? "fs" : "vs",ci,(unsigned long long)ca); for(int k=0;k<nv;k++) trace_note(" d[%d]=(%.6g,%.6g,%.6g,%.6g)",k,v[k*4],v[k*4+1],v[k*4+2],v[k*4+3]); trace_note("\n"); } } } }
  char nm[40]; tr_thumb(g_rt[0],nm); trace_note("  result rt0: %s\n",nm); }

static void trace_frame(void){
  if(g_tr_on){
    trace_note("==== end of frame. textures used: %d ====\n",g_tr_ntex);
    for(int i=0;i<g_tr_ntex;i++){ Tex* t=g_tr_tex[i];
      trace_note("tex #%d %llx %ux%ux%u fmt=%x target=%x levels=%u rt=%d\n",i,(unsigned long long)t->gva,t->w,t->h,t->d,t->fkey,t->target,t->levels,t->is_rt);
      { const char* rw=getenv("SWR_TRACE_RAW"); if(rw && strtoull(rw,NULL,16)==t->gva && !t->f.compressed){   /* test only: level 0 as floats + the guest bytes */
          size_t n=(size_t)t->w*t->h*(t->target==GL_TEXTURE_2D? 1 : t->d)*4; float* px=malloc(n*4); char pth[256];
          if(px){ glBindTexture(t->target,t->id); glPixelStorei(GL_PACK_ALIGNMENT,4); glGetTexImage(t->target,0,GL_RGBA,GL_FLOAT,px); snprintf(pth,sizeof pth,"captures/traces/raw_%llx_%ux%u_gl.f32",(unsigned long long)t->gva,t->w,t->h); FILE* f=fopen(pth,"wb"); if(f){ fwrite(px,4,n,f); fclose(f); } free(px); mb_reset(); }
          u8* g=gmem_ptr(t->gva,t->size); snprintf(pth,sizeof pth,"captures/traces/raw_%llx_%ux%u_mem.bin",(unsigned long long)t->gva,t->w,t->h); if(g){ FILE* f=fopen(pth,"wb"); if(f){ fwrite(g,1,t->size,f); fclose(f); } }
          trace_note("   raw dump: %ux%ux%u size %llu\n",t->w,t->h,t->d,(unsigned long long)t->size); } }
      if(!t->f.depth && !t->f.is_int && !t->f.compressed && (u64)t->w*t->h*t->d<=4096 && !g_gles && (t->target==GL_TEXTURE_2D || t->target==GL_TEXTURE_3D)){
        /* small textures (exposure, LUTs): first texel + average */
        u32 W=t->is_rt? SC(t->w) : t->w, H=t->is_rt? SC(t->h) : t->h, D= t->target==GL_TEXTURE_3D? t->d : 1; float* px=malloc((size_t)W*H*D*16);
        if(px){ glBindTexture(t->target,t->id); glPixelStorei(GL_PACK_ALIGNMENT,4); glGetTexImage(t->target,0,GL_RGBA,GL_FLOAT,px); double m[4]={0};
          for(u32 k=0;k<W*H*D;k++) for(int c=0;c<4;c++) m[c]+=px[k*4+c];
          trace_note("   texel0=(%.4g,%.4g,%.4g,%.4g) mean=(%.4g,%.4g,%.4g,%.4g)\n",px[0],px[1],px[2],px[3],m[0]/(W*H*D),m[1]/(W*H*D),m[2]/(W*H*D),m[3]/(W*H*D)); free(px); mb_reset(); } }
      if(t->f.depth || t->f.is_int || (t->target!=GL_TEXTURE_2D && t->target!=GL_TEXTURE_2D_ARRAY)) continue;
      /* GPU downsizes to max 512 and we read only that; layer 0 for arrays */
      u32 w=t->is_rt? SC(t->w) : t->w, h=t->is_rt? SC(t->h) : t->h;
      u32 st=1; while(w/st>512 || h/st>512) st*=2; u32 ow=w/st? w/st : 1, oh=h/st? h/st : 1;
      u8* o=malloc((size_t)ow*oh*4); if(!o) continue; int ok=0;
      if(!t->f.compressed){ GLuint tt=0, fb=0; glGenTextures(1,&tt); glBindTexture(GL_TEXTURE_2D,tt); glTexStorage2D(GL_TEXTURE_2D,1,GL_RGBA8,ow,oh);
        glGenFramebuffers(1,&fb); glBindFramebuffer(GL_READ_FRAMEBUFFER,g_rfbo);
        if(t->target==GL_TEXTURE_2D_ARRAY) glFramebufferTextureLayer(GL_READ_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,t->id,0,0); else glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,t->id,0);
        glReadBuffer(GL_COLOR_ATTACHMENT0); glBindFramebuffer(GL_DRAW_FRAMEBUFFER,fb); glFramebufferTexture2D(GL_DRAW_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,tt,0);
        if(glCheckFramebufferStatus(GL_READ_FRAMEBUFFER)==GL_FRAMEBUFFER_COMPLETE && glCheckFramebufferStatus(GL_DRAW_FRAMEBUFFER)==GL_FRAMEBUFFER_COMPLETE){
          glDisable(GL_SCISSOR_TEST); glDisable(GL_FRAMEBUFFER_SRGB); glColorMaski(0,1,1,1,1); { GLenum bb=GL_COLOR_ATTACHMENT0; glDrawBuffers(1,&bb); }
          glBlitFramebuffer(0,0,(GLint)w,(GLint)h,0,0,(GLint)ow,(GLint)oh,GL_COLOR_BUFFER_BIT,GL_LINEAR);
          glBindFramebuffer(GL_READ_FRAMEBUFFER,fb); glReadBuffer(GL_COLOR_ATTACHMENT0); glPixelStorei(GL_PACK_ALIGNMENT,1); glReadPixels(0,0,ow,oh,GL_RGBA,GL_UNSIGNED_BYTE,o); ok=1; }
        glBindFramebuffer(GL_FRAMEBUFFER,g_fbo); glDeleteFramebuffers(1,&fb); glDeleteTextures(1,&tt); state_dirty(); mb_reset(); }
      if(!ok && t->target==GL_TEXTURE_2D && (u64)w*h<=(1u<<20)){ u8* px=malloc((size_t)w*h*4);
        if(px){ glBindTexture(GL_TEXTURE_2D,t->id); glPixelStorei(GL_PACK_ALIGNMENT,1); glGetTexImage(GL_TEXTURE_2D,0,GL_RGBA,GL_UNSIGNED_BYTE,px);
          for(u32 y=0;y<oh;y++) for(u32 x=0;x<ow;x++) memcpy(o+((size_t)y*ow+x)*4,px+((size_t)y*st*w+x*st)*4,4); free(px); ok=1; } }
      if(ok){ char p[160]; snprintf(p,sizeof p,"captures/traces/tex%03d_%llx_%ux%u_f%x%s.ppm",i,(unsigned long long)t->gva,t->w,t->h,t->fkey,t->is_rt?"_rt":""); tr_save(p,o,ow,oh); }
      free(o); }
    fclose(g_tr); g_tr=NULL; g_tr_on=0; LOG("trace: frame saved in captures/traces (%d draws, %d images)\n",g_tr_n,g_tr_img); fflush(NULL); }
  { static int envf=-2; if(envf==-2){ const char* e=getenv("SWR_TRACE"); envf= e? atoi(e) : -1; } if(envf>=0 && (int)g_frame==envf) g_tr_arm=1; }
  if(g_tr_arm){ g_tr_arm=0; plat_mkdir("captures"); plat_mkdir("captures/traces"); g_tr=fopen("captures/traces/trace.txt","w");
    g_tr_on= g_tr!=NULL; g_tr_n=0; g_tr_img=0; g_tr_ntex=0; g_tr_nsh=0;
    for(int k=0;k<TEXH;k++) for(Tex* t=texh[k];t;t=t->next) t->tr_last=0;
    LOG("trace: recording the next frame...\n"); }
}
static void lsfg_pump(void); static int g_lfn;
void cs_flush_pending(void);

/* Detailed paired lighting capture. Only enabled by SWR_CAPTURE_LIGHTING. */
typedef struct { u64 hash, addr; u32 size; float values[128]; } LightingPayload;
static LightingPayload lp_current[512],lp_previous[512];static u32 lp_count,lp_prev_count,lp_frame=~0u;
static void lighting_payload(Sh* fs){
  static int on=-1;if(on<0)on=getenv("SWR_CAPTURE_LIGHTING")!=NULL;if(!on)return;
  if(lp_frame!=g_frame){lp_frame=g_frame;lp_count=0;}
  if(lp_count>=512)return;LightingPayload*p=&lp_current[lp_count++];memset(p,0,sizeof *p);p->hash=fs->hash;p->addr=g_cb.cb[4][3];
  u32 n=g_cb.cbsize[4][3];if(n>sizeof p->values)n=sizeof p->values;p->size=n;if(p->addr&&n)gmem_read(p->addr,p->values,n);
}
void r3d_draw_gl(GpuChannel* ch, int indexed, u32 topology, u32 first, u32 count, u32 base_vertex, u32 base_instance, u32 instances){
  gw_sync();   /* counters the previous draw updated */
  u32* r=ch->r3d; g_draws++;
  if(g_lfn && !(g_draws&15)) lsfg_pump();   /* push pending generated frames out on time even mid-frame */
  if(!count) return;
  /* shaders */
  u64 code=((u64)r[0x582]<<32)|r[0x583];
  Sh* vs=NULL; Sh* fs=NULL;
  u32 attr_int=0, attr_sint=0;
  for(int i=0;i<32;i++){ u32 a=r[0x458+i]; u32 ty=(a>>27)&7; if(ty==3||ty==4){ attr_int|=1u<<i; if(ty==3) attr_sint|=1u<<i; } }
  u32 attr_inst=0;   /* attributes from an instanced vertex buffer (the 16 bound below), read by the vertex shader itself */
  if(g_ia_bind && g_sep>0) for(int i=0;i<16;i++){ u32 a=r[0x458+i]; u32 b=a&31; if(!((a>>6)&1) && (r[0x700+b*4]&0x1000) && r[0x620+b]) attr_inst|=1u<<i; }
  /* stage slots: 0 VertexA, 1 VertexB, 2 TessCtrl, 3 TessEval, 4 Geometry, 5 Fragment.
     VertexB is always on even with the enable bit clear (NVN doesn't set it) */
  g_last_r3d=r;
  for(int i=1;i<6;i+=4){ u32 cfg=r[0x800+i*0x10]; if(i!=1 && !(cfg&1)) continue; u64 addr=code+r[0x801+i*0x10];
    { extern volatile unsigned long long g_glq_wait_ns; u64 w0=g_glq_wait_ns;
      if(i==1){ g_vs_iak=attr_inst; TM(TM_SH,vs=shader_get(addr,ST_VS,attr_int,attr_sint)); g_vs_iak=0; } else TM(TM_SH,fs=fs_get_keyed(ch,addr));
      g_sh_glw_ns+=g_glq_wait_ns-w0; } }
  /* geometry stage (separate programs only): keyed by the input primitive and the vertex stage's outputs, which a
     passthrough shader sends on. SWR_NO_GS=1: draw without it as before */
  Sh* gs=NULL;
  { static int nogs=-1; if(nogs<0) nogs=getenv("SWR_NO_GS")!=NULL;
    if((r[0x840]&1) && g_sep>0 && !nogs && vs && !(r[0x820]&1) && !(r[0x830]&1)){
      u32 cls= topology==0? 0 : topology<=3? 1 : (topology==10||topology==11)? 3 : (topology==12||topology==13)? 4 : 2;
      TM(TM_SH,gs=shader_get(code+r[0x841],ST_GS,cls|((vs->si.out_mask&0xFFFFu)<<4),0));
      if(gs && (gs->failed || !gs->src)) gs=NULL;
      { static u64 gl_[16]; static int ngl; u64 ga=code+r[0x841]; int k=0; for(;k<ngl;k++) if(gl_[k]==ga) break;
        if(k==ngl && ngl<16){ gl_[ngl++]=ga; LOG("gpu: geometry shader at %llx (%s, input class %u, rt0 %ux%u layers %u)%s\n",(unsigned long long)ga,gs? "translated" : "not translated",cls,r[0x202],r[0x203],r[0x206]&0xFFFF,
          gs && gs->si.unsupported? " with untranslated instructions" : ""); } } } }
  if(((r[0x820]|r[0x830])&1) || ((r[0x840]&1) && !gs)){ /* tess / geometry: not translated yet, draw with just VS+FS */
    static u64 gseen[16]; static int ng; u64 ga=code+r[0x841]; int k=0; for(;k<ng;k++) if(gseen[k]==ga) break;
    if(k==ng && ng<16){ gseen[ng++]=ga; LOG("gpu: draw uses unsupported stages:%s%s%s (gs at %llx, rt0 %ux%u layers %u 3d %u) - drawn without them\n",(r[0x820]&1)?" TessCtrl":"",(r[0x830]&1)?" TessEval":"",(r[0x840]&1)?" Geometry":"",
        (unsigned long long)ga,r[0x202],r[0x203],r[0x206]&0xFFFF,(r[0x205]>>16)&1);
      if(r[0x840]&1){ plat_mkdir("captures"); char fp[160]; snprintf(fp,sizeof fp,"captures/gs_%02d.bin",ng); u8* b=malloc(0x8000); gmem_read(ga,b,0x8000); FILE* f=fopen(fp,"wb"); if(f){ fwrite(b,1,0x8000,f); fclose(f); } free(b); } }
    trace_note("WARNING: unsupported stages enabled (tess/geometry)\n"); }
  if(vs && !fs){ /* depth-only passes: use an empty FS */
    static Sh nullfs; static char nsrc[64]; if(!nullfs.gl && !nullfs.failed){ char e[512]; if(g_gles) snprintf(nsrc,sizeof nsrc,"#version 320 es\nvoid main(){}\n"); else snprintf(nsrc,sizeof nsrc,"#version %d core\nvoid main(){}\n",g_glsl_version); nullfs.stage=ST_FS; nullfs.hash=0x4E554C4C46530001ull; nullfs.src=nsrc; nullfs.gl=compile(GL_FRAGMENT_SHADER,nsrc,e,sizeof e); if(!nullfs.gl) nullfs.failed=1; }
    fs=&nullfs; }
  if(!vs || !fs){ st_noshader++; trace_note("DRAW SKIPPED: no shader\n"); return; }
  if(vs->failed || fs->failed){ st_shfail++; trace_note("DRAW SKIPPED: failed shader vs=%016llx(%d) fs=%016llx(%d)\n",(unsigned long long)vs->hash,vs->failed,(unsigned long long)fs->hash,fs->failed); return; }
  Prog* p=NULL; GLuint vpp=0, atp=0; GLint vpl=-1, atl=-1;
  /* draws into tables (3D/array RTs, or <= 64x64) usually happen once at level load. if we skip them while the
     shader compiles the table stays empty forever, so wait for the compile here (one hitch) */
  int must_wait=0;
  { u32 ctl=r[0x487]; if((ctl&15)>=1){ u32* q=&r[0x200+((ctl>>4)&7)*0x10];
      if(q[0]|q[1]){ if(((q[5]>>16)&1) || (q[6]&0xFFFF)>1 || (q[2] && q[3] && q[2]<=64 && q[3]<=64)) must_wait=1; } } }
  /* on a loading screen or fade (and the first frame after it) a draw waits for its shaders instead of being skipped,
     within the frame's budget: the area appears whole instead of with missing pieces. During play nothing changes.
     Ported from the sibling's async shader subsystem (load waits + frame hold); the g_must_wait drop-and-compile
     wrapper arrives with the driver-parallel compile port (phase 2). */
  extern volatile unsigned long long g_video_last_ns;
  if(!must_wait && g_sep>0 && g_lf_light && !getenv_cached_nolw() && plat_ns()-g_video_last_ns>2000000000ull &&((vs->sps!=2 && vs->sps!=3) || (fs->sps!=2 && fs->sps!=3))){
    u64 budget= g_lf_reveal? 1000000000ull : 250000000ull;
    if(g_lf_wait_ns<budget){ u64 t0=plat_ns(); g_must_wait=1;   /* no frame presents during the spin, so pc_step cannot run: sps 4 shaders check completion directly while waited for */
      while((!sh_sep_ready(vs) || !sh_sep_ready(fs)) && plat_ns()-t0<budget-g_lf_wait_ns) plat_sleep_ns(500000);
      g_must_wait=0; u64 dt=plat_ns()-t0; g_lf_wait_ns+=dt; st_lf_waits++; st_lf_wait_ns+=dt; } }
  { /* While playing too: a draw whose shader is still building waits for it, up to SWR_DRAW_WAIT_MS per frame, instead
       of being skipped. Skipped, an object's depth pass drew but its material pass didn't, and lighting made it a flat
       cream shape, and the skipped draws left the previous frame's pixels on screen, piling up as ghost images.
       SWR_DRAW_WAIT_MS=0 (default): skip as before; the frame hold in present_addr covers the visual side */
    static int budget_ms=-1; if(budget_ms<0){ const char* e=getenv("SWR_DRAW_WAIT_MS"); budget_ms= e? atoi(e) : 0; }
    static u64 dw_ns; static u32 dw_frame;
    if(!must_wait && g_sep>0 && budget_ms>0 && ((vs->sps!=2 && vs->sps!=3) || (fs->sps!=2 && fs->sps!=3))){
      if(dw_frame!=g_frame){ dw_frame=g_frame; dw_ns=0; }
      u64 budget=(u64)budget_ms*1000000ull;
      if(dw_ns<budget){ u64 t0=plat_ns(); g_must_wait=1;
        while((!sh_sep_ready(vs) || !sh_sep_ready(fs)) && plat_ns()-t0<budget-dw_ns) plat_sleep_ns(500000);
        g_must_wait=0; u64 dt=plat_ns()-t0; dw_ns+=dt; st_dw_waits++; st_dw_ns+=dt; } } }
  if(must_wait && g_sep>0){ u64 t0=plat_ns(); g_must_wait=1; while((!sh_sep_ready(vs) || !sh_sep_ready(fs)) && plat_ns()-t0<3000000000ull) plat_sleep_ns(500000); g_must_wait=0; st_waited++;
    { u64 dt=plat_ns()-t0; static int said; if(dt>100000000ull && said<200){ said++; LOG("shaders: a draw that must have its shaders waited %.0f ms (vs %016llx fs %016llx)\n",dt/1e6,(unsigned long long)vs->hash,(unsigned long long)fs->hash); } } }
  if(g_sep>0){ int rv, rf; TM(TM_SHREADY,(rv=sh_sep_ready(vs), rf=sh_sep_ready(fs)));
    if(gs && must_wait){ u64 t0=plat_ns(); g_must_wait=1; while(!sh_sep_ready(gs) && plat_ns()-t0<3000000000ull) plat_sleep_ns(500000); g_must_wait=0; }
    if(gs && !sh_sep_ready(gs)){ st_compiling++; trace_note("DRAW SKIPPED: compiling\n"); return; }
    if(gs && !gs->sp) gs=NULL;   /* failed to compile: draw without it, as before */
    if(!rv || !rf){ st_compiling++; trace_note("DRAW SKIPPED: compiling\n"); return; }
    if(!vs->sp || !fs->sp){ st_noprog++; trace_note("DRAW SKIPPED: shader without program vs=%016llx fs=%016llx\n",(unsigned long long)vs->hash,(unsigned long long)fs->hash); return; }
    vpp=vs->sp; vpl=vs->uloc; atp=fs->sp; atl=fs->uloc; }
  else {
  p=program_get(vs,fs);
  if(must_wait){ u64 t0=plat_ns(); while(!program_ready(p) && plat_ns()-t0<3000000000ull) plat_sleep_ns(500000); st_waited++; }
  if(!program_ready(p)){ st_compiling++; trace_note("DRAW SKIPPED: compiling\n"); return; }
  vpp=atp=p->p; vpl=p->vp_loc; atl=p->at_loc;
  if(!p->p){ st_noprog++;
    { static int said; if(said<5){ said++; LOG("gpu: program not linked vs=%016llx fs=%016llx active stages:%s%s%s%s%s%s\n",(unsigned long long)vs->hash,(unsigned long long)fs->hash,
        (r[0x800]&1)?" VertexA":"",(r[0x810]&1)?" VertexB":"",(r[0x820]&1)?" TessCtrl":"",(r[0x830]&1)?" TessEval":"",(r[0x840]&1)?" Geometry":"",(r[0x850]&1)?" Fragment":""); } } trace_note("DRAW SKIPPED: link failed vs=%016llx fs=%016llx\n",(unsigned long long)vs->hash,(unsigned long long)fs->hash); return; } }
  g_draw_layered=vs->si.writes_layer || (gs && gs->si.writes_layer);
  TM(TM_STATE,bind_framebuffer(ch));
  if(g_nrt && g_rt[0]){ g_last_cw=g_rt[0]->w; g_last_ch=g_rt[0]->h; }
  { extern int g_opt_shadows; /* shadows=0: skip depth-only passes at a different size (shadow maps) */
    if(!g_opt_shadows && !g_nrt && g_zt && (g_zt->w!=g_last_cw || g_zt->h!=g_last_ch)){ trace_note("DRAW SKIPPED: shadow\n");
      /* ...and clear the map to far (1.0) once a frame so it reads as fully lit instead of black */
      { extern int g_frames; if(g_zt->skipclr!=g_frames+1){ g_zt->skipclr=g_frames+1;
        static PFNGLCLEARTEXIMAGEPROC p_cz; if(!p_cz) p_cz=(PFNGLCLEARTEXIMAGEPROC)backend_gl_proc("glClearTexImage");
        if(p_cz){ if(g_zt->f.fmt==GL_DEPTH_STENCIL){ struct { float d; u32 s; } ds={1.0f,0}; p_cz(g_zt->id,0,GL_DEPTH_STENCIL,GL_FLOAT_32_UNSIGNED_INT_24_8_REV,&ds); }
          else { float one=1.0f; p_cz(g_zt->id,0,GL_DEPTH_COMPONENT,GL_FLOAT,&one); } g_zt->wgen++; } } }
      return; } }
  if(!g_nrt && !g_zt){ st_nort++; trace_note("DRAW SKIPPED: no target\n"); return; }
  st_drawn++;
  if(g_sep>0){ if(!g_pipe_on){ glUseProgram(0); p_bpp(g_pipe); g_pipe_on=1; }
    if(g_pipe_vs!=vpp){ p_ups(g_pipe,0x00000001 /* VERTEX_SHADER_BIT */,vpp); g_pipe_vs=vpp; }
    if(g_pipe_fs!=atp){ p_ups(g_pipe,0x00000002 /* FRAGMENT_SHADER_BIT */,atp); g_pipe_fs=atp; }
    { GLuint gp= gs? gs->sp : 0; if(g_pipe_gs!=gp){ p_ups(g_pipe,0x00000004 /* GEOMETRY_SHADER_BIT */,gp); g_pipe_gs=gp; } } }
  else glUseProgram(p->p);
  dlg_jitter(r);
  { static u64 sk[8]; static int nsk=-1; if(nsk<0){ nsk=0; const char* e=getenv("SWR_DBG_SKIPVS"); while(e && *e && nsk<8){ sk[nsk++]=strtoull(e,(char**)&e,16); if(*e==',') e++; else break; } }   /* debugging: skip draws by vertex or pixel shader hash */
    for(int q=0;q<nsk;q++) if(vs->hash==sk[q] || fs->hash==sk[q]){ trace_note("DRAW SKIPPED: debug\n"); return; } }
  TM(TM_STATE,apply_state(ch));
  /* view volume clip control (0x64F): bits 3/4 clamp depth at the near/far planes instead of clipping. Prime 4 sets
     both on every draw (0x101a); without the clamp, geometry right at a plane (its shadow-tile reset triangles, the
     first-person cannon close to the near plane) was cut away */
  { static int cl=-1, noclamp=-1; if(noclamp<0) noclamp=getenv("SWR_NO_DEPTH_CLAMP")!=NULL; int want= (r[0x64F]&0x18)!=0 && !noclamp; if(want!=cl){ if(want) glEnable(0x864F /* GL_DEPTH_CLAMP */); else glDisable(0x864F); cl=want; } }
  { static u64 dh=1; static int nd; if(dh==1){ const char* e=getenv("SWR_DBG_CBDUMP"); dh= e? strtoull(e,NULL,16) : 0; }   /* debugging: one draw's constant buffers (+ an RT) to captures/cbdump */
    static int armed; if(dh && fs->hash==dh && !armed){ FILE* g=fopen("captures/cbdump/go","rb"); if(g){ fclose(g); remove("captures/cbdump/go"); armed=1; nd=0; } }   /* armed by creating the file */
    if(dh && fs->hash==dh && armed && nd<3){ nd++; if(nd==3) armed=0; plat_mkdir("captures"); plat_mkdir("captures/cbdump");
      for(int st=0;st<5;st+=4) for(int i=0;i<18;i++){ u64 a=g_cb.cb[st][i]; u32 sz=g_cb.cbsize[st][i]; if(!a || !sz) continue; if(sz>65536) sz=65536;
        u8* b=malloc(sz); gmem_read(a,b,sz); char fp[128]; snprintf(fp,sizeof fp,"captures/cbdump/d%d_s%d_cb%d.bin",nd,st,i); FILE* f=fopen(fp,"wb"); if(f){ fwrite(b,1,sz,f); fclose(f); } free(b); }
      const char* ra=getenv("SWR_DBG_RTDUMP"); if(ra){ Tex* t=tex_find_rt(strtoull(ra,NULL,16)); if(t){ size_t n=(size_t)SC(t->w)*SC(t->h)*(t->f.bpp? t->f.bpp : 4); u8* px=malloc(n);
          glBindTexture(GL_TEXTURE_2D,t->id); glPixelStorei(GL_PACK_ALIGNMENT,1); glGetTexImage(GL_TEXTURE_2D,0,t->f.fmt,t->f.type,px);
          char fp[128]; snprintf(fp,sizeof fp,"captures/cbdump/d%d_rt_%ux%u_bpp%u.bin",nd,(u32)SC(t->w),(u32)SC(t->h),t->f.bpp); FILE* f=fopen(fp,"wb"); if(f){ fwrite(px,1,n,f); fclose(f); } free(px); state_dirty(); } }
      LOG("debug: constant buffers of %016llx dumped (%d)\n",(unsigned long long)dh,nd); } }
  lighting_payload(fs);

  { float vt[2]; memcpy(vt,&r[0x280],8); float fl[4]={ vt[1]<0? -1.f : 1.f, p_clip? 0.f : (float)(r[0x35F]&1), 0, 0 };
    if(gs){ if(gs->uloc!=-1 && (!gs->lu_ok || memcmp(gs->lu,fl,16))){ memcpy(gs->lu,fl,16); gs->lu_ok=1; prog_u4(gs->sp,gs->uloc,0,fl); }
      fl[0]=1.f; fl[1]=0.f; }   /* the geometry stage transforms; the vertex stage hands over its positions as they are */
    if(vpl!=-1){ if(g_sep>0){ if(!vs->lu_ok || memcmp(vs->lu,fl,16)){ memcpy(vs->lu,fl,16); vs->lu_ok=1; prog_u4(vpp,vpl,0,fl); } } else prog_u4(vpp,vpl,0,fl); } }
  if(atl!=-1){ /* alpha test: 0x4BB enable, 0x4C4 ref, 0x4C5 func (GL 0x200.. or D3D 1..8) */
    u32 fn=r[0x4C5]; int f= fn>=0x200 && fn<=0x207? (int)(fn-0x200) : fn>=1 && fn<=8? (int)fn-1 : 7; float ref; memcpy(&ref,&r[0x4C4],4);
    float at[4]={ (r[0x4BB]&1)? 1.f : 0.f, (float)f, ref, 0 };
    if(g_sep>0){ if(!fs->lu_ok || memcmp(fs->lu,at,16)){ memcpy(fs->lu,at,16); fs->lu_ok=1; prog_u4(atp,atl,1,at); } } else prog_u4(atp,atl,1,at); }
  TM(TM_CB,(upload_cbufs(0,vs), upload_cbufs(4,fs)));
  TM(TM_GB,(bind_gbufs(0,vs), bind_gbufs(4,fs), bind_imgs(ch,0,vs), bind_imgs(ch,4,fs)));
  TM(TM_TEX,(bind_textures(ch,0,vs), bind_textures(ch,4,fs)));
  if(gs){ upload_cbufs(3,gs); bind_gbufs(3,gs); bind_textures(ch,3,gs); }
  dlg_draw();
  if(g_dlg.need && dlg_eval()){   /* DLSS ran before this draw: its framebuffer, program and state again */
    bind_framebuffer(ch);
    if(g_sep>0){ glUseProgram(0); p_bpp(g_pipe); g_pipe_on=1; p_ups(g_pipe,0x00000001,vpp); g_pipe_vs=vpp; p_ups(g_pipe,0x00000002,atp); g_pipe_fs=atp; g_pipe_gs= gs? gs->sp : 0; p_ups(g_pipe,0x00000004,g_pipe_gs); }
    else glUseProgram(p->p);
    dlg_jitter(r); apply_state(ch); mb_reset(); TM(TM_TEX,(bind_textures(ch,0,vs), bind_textures(ch,4,fs))); }
  if(g_diag_draws>0 && g_rt[0] && g_rt[0]->w>=640){ g_diag_draws--; capture_draw(ch,indexed,first,count);
    float vt[6]; memcpy(vt,&r[0x280],24);
    LOG("draw %llu: vs %016llx fs %016llx rt0 %ux%u fmt=%x zt=%s count=%u inst=%u topo=%u\n",(unsigned long long)g_draws,(unsigned long long)vs->hash,(unsigned long long)fs->hash,
      g_rt[0]->w,g_rt[0]->h,g_rt[0]->fkey,g_zt? "yes":"no",count,instances,topology);
    LOG("   viewport scale(%.1f,%.1f,%.2f) center(%.1f,%.1f,%.2f) zmode=%u scissor=%u mask0=%x common=%u blend0=%u eq=%x src=%x dst=%x ztest=%u zfunc=%x zwrite=%u cull=%u\n",
      vt[0],vt[1],vt[2],vt[3],vt[4],vt[5],r[0x35F]&1,r[0x380]&1,r[0x680],r[0x3E4],r[0x4D8],r[0x4B9]? r[0x781] : r[0x4D0],r[0x4B9]? r[0x782] : r[0x4D1],r[0x4B9]? r[0x783] : r[0x4D2],r[0x4B3],r[0x4C3],r[0x4BA],r[0x646]);
    LOG("   vs: %d textures, cbufs %x   fs: %d textures, cbufs %x, sph outputs %x\n",vs->si.ntex,vs->si.cbuf_mask,fs->si.ntex,fs->si.cbuf_mask,fs->si.sph[18]);
    for(int k=0;k<fs->si.ntex && k<6;k++){ ShTex* st=&fs->si.tex[k]; u32 tcb=r[0x982]; u32 hd=sh_tex_handle(4,tcb,st);
      u64 tb=((u64)r[0x55D]<<32)|r[0x55E]; u32 tic[8]; gmem_read(tb+(hd&0xFFFFF)*32ull,tic,32);
      LOG("   fs tex%d: handle=%x tic fmt=%x %ux%u type=%u addr=%llx\n",k,hd,tic[0]&0x7FFFF,(tic[4]&0xFFFF)+1,(tic[5]&0xFFFF)+1,(tic[4]>>23)&0xF,(unsigned long long)(((u64)(tic[2]&0xFFFF)<<32)|tic[1])); }
  }
  /* vertex attribs */
  u64 tb0_=plat_ns();
  glBindVertexArray(g_vao);
  u32 used=vs->si.in_mask;
  /* instanced attributes the vertex shader reads itself (shader.h): the k-th one's buffer at storage binding g_ia_bind+k,
     where it is and how to decode it in swr_iap[k] */
  u32 iaf= vs->ia_req? swr_ia_mask(vs->ia_req,used,vs->si.ngbuf) : 0, ia_done=0, ia_p[64]; int ia_n=0;
  for(u32 m=iaf;m;m&=m-1) ia_n++;
  /* attrib state cache for g_vao */
  static u32 va_en; static u32 va_key[16][8]; static int va_const[16];
  if(g_va_inval){ g_va_inval=0; memset(va_key,0,sizeof va_key); }
#define VA_OFF(i_) do{ if(va_en&(1u<<(i_))){ glDisableVertexAttribArray(i_); va_en&=~(1u<<(i_)); } }while(0)
  for(int i=0;i<16;i++){
    if(!(used&(1u<<i))){ VA_OFF(i); continue; }
    u32 a=r[0x458+i]; u32 buf=a&31; int constant=(a>>6)&1; u32 off=(a>>7)&0x3FFF; u32 size=(a>>21)&0x3F, ty=(a>>27)&7; int bgra=(a>>31)&1;
    u32* va=&r[0x700+buf*4];
    if(constant || !(va[0]&0x1000)){ VA_OFF(i); if(!va_const[i]){ glVertexAttrib4f(i,0,0,0,1); va_const[i]=1; } continue; }
    u64 start=((u64)va[1]<<32)|va[2]; u64 lim=((u64)r[0x7C0+buf*2]<<32)|r[0x7C1+buf*2]; u32 stride=va[0]&0xFFF;
    u64 len= lim>=start? lim-start+1 : 0; if(len>64u<<20) len=64u<<20;
    if(!len) { VA_OFF(i); continue; }
    /* Draws into one vertex buffer each bind it from their own first vertex to the buffer's end (same limit, start a
       few bytes further on). Cached by (start, length), every draw was a separate entry that hashed and uploaded the
       whole tail again: Metroid Prime 4 uploaded 50-60 MB of vertices a frame in gameplay (30-40 FPS). Keyed on the
       limit instead: one region per buffer, from the lowest start seen (grows within 16 MB), bound at an offset */
    u64 vb_base=start;
    { static int share=-1; if(share<0) share=!getenv("SWR_NO_VB_SHARE");
      if(share && lim>=start){ static u64 vl_lim[2048], vl_lo[2048]; u32 h=(u32)((lim>>4)^(lim>>20))&2047;
        if(vl_lim[h]!=lim || start<vl_lo[h]){ if(vl_lim[h]==lim && vl_lo[h]-start>(16u<<20)) vl_lo[h]=start; else if(vl_lim[h]!=lim){ vl_lim[h]=lim; vl_lo[h]=start; } else vl_lo[h]=start; }
        if(start-vl_lo[h]<=(16u<<20)){ vb_base=vl_lo[h]; len=lim-vb_base+1; if(len>64u<<20){ len=64u<<20; vb_base=start; len=lim-start+1; if(len>64u<<20) len=64u<<20; } } } }
    GLuint vbid=buf_cached(GL_ARRAY_BUFFER,vb_base,len); off+=(u32)(start-vb_base);
    u32 cnt=attr_count(size); GLint gcnt; GLenum gt; GLboolean norm; u32 iafmt=va_fmt(size,ty,bgra,&gcnt,&gt,&norm);
    u32 div= r[0x620+buf]? (va[3]? va[3] : 1) : 0;
    if((iaf>>i)&1){ int k=0; for(u32 m=iaf&((1u<<i)-1u);m;m&=m-1) k++;
      VA_OFF(i); va_key[i][0]=0; va_const[i]=0;   /* not a hardware attribute now; specified again if it becomes one */
      ia_p[k*4]=off; ia_p[k*4+1]=stride; ia_p[k*4+2]=iafmt; ia_p[k*4+3]=div? div : 1;
      glBindBufferBase(GL_SHADER_STORAGE_BUFFER,(GLuint)(g_ia_bind+k),vbid); ia_done|=1u<<k; continue; }
    u32 key[8]={vbid,(u32)gcnt,gt,(u32)norm|((ty==3||ty==4)? 2u : 0u),stride,off,div,cnt};
    if(!(va_en&(1u<<i))){ glEnableVertexAttribArray(i); va_en|=1u<<i; }
    va_const[i]=0;
    if(memcmp(va_key[i],key,sizeof key)){ memcpy(va_key[i],key,sizeof key);
      if(ty==3||ty==4) glVertexAttribIPointer(i,cnt,gt,stride,(void*)(size_t)off);
      else glVertexAttribPointer(i,gcnt,gt,norm,stride,(void*)(size_t)off);
      glVertexAttribDivisor(i,div); }
  }
  if(iaf){ static GLuint ia_dummy;   /* an attribute without data reads (0,0,0,1): no components, from a small zero buffer */
    { static int said; if(!said){ said=1; LOG("gpu: first draw reading instanced attributes in the vertex shader: frame %u, vs %016llx, attributes %x\n",g_frame,(unsigned long long)vs->hash,iaf); } }
    for(int k=0;k<ia_n;k++) if(!((ia_done>>k)&1)){ if(!ia_dummy){ static const u32 z[16]; glGenBuffers(1,&ia_dummy); glBindBuffer(GL_SHADER_STORAGE_BUFFER,ia_dummy); glBufferData(GL_SHADER_STORAGE_BUFFER,sizeof z,z,GL_STATIC_DRAW); }
      ia_p[k*4]=ia_p[k*4+1]=ia_p[k*4+2]=0; ia_p[k*4+3]=1; glBindBufferBase(GL_SHADER_STORAGE_BUFFER,(GLuint)(g_ia_bind+k),ia_dummy); }
    if(vs->ia_sp!=vpp || vs->ia_n!=ia_n || memcmp(vs->ia_last,ia_p,(size_t)ia_n*16)){ memcpy(vs->ia_last,ia_p,(size_t)ia_n*16); vs->ia_n=ia_n; vs->ia_sp=vpp; glq_prog_uniform_iap(vpp,ia_n,ia_p); } }
  /* build 19: the veil stopgap moved to the consumption side. Build 18's copy-time gate never fired: the frozen
     snapshot is not filled by a whole-copy blit through r3d_blit_gl (a full session of veiled frames logged zero
     stopgap lines, and the veiled frame's trace shows the composite sampling the freeze RT with no whole copy
     anywhere in the frame - the fill rides a path neither the trace nor the blit gate can see). The composite
     draw itself has a signature the bloom downsamples that share its shader cannot fake: full-res color target,
     blend SRC_ALPHA/ONE_MINUS_SRC_ALPHA, and slot 0 resolving to an RT of exactly the target's dimensions. The
     shader source (captures/traces/sh_0ac4985fbc19f264_fs.glsl) is a bare gain stage and its gains are 1 on the
     veil frame, so the lift is the freeze RT's encoded bytes being sampled as linear and re-encoded on write;
     this halves src inside the blend equation instead: dst = src*fac + dst*(1-srcA), landing the veiled frame
     near half brightness in display bytes while alpha and every other draw stay untouched. SWR_VEIL_DIM=0
     disables, =<factor> overrides. Restored right after the draw so the next draw sees the game's own state. */
  static int g_vsrgb, g_vdim_pend;
  {
    static int vdim=-1, vsaid;   /* build 19.2: vf was a per-call local, so every call after
       the first multiplied src by uninitialized stack (the log caught x3.08e-41, a denormal) - black frames plus
       flicker. Static now, initialized once. Also: the gate now requires the exact composite shader hash (a menu/
       overlay pass was matching the old signature during normal play at 16s) and a leaked override from an early-
       return draw path is restored at hook entry instead of poisoning every later draw. */
    if(vdim<0){ const char* e=getenv("SWR_VEIL_FIX"); vdim= (e && atof(e)==0.f)? 0 : 1; }
    if(g_vdim_pend){ g_vdim_pend=0; if(g_vsrgb) glEnable(GL_FRAMEBUFFER_SRGB); }
    Tex* vt=g_rt[0];
    if(vdim && vt && !vt->f.depth && vt->target==GL_TEXTURE_2D && vt->w>=1200 && vt->h>=600 && fs && fs->hash==0x0ac4985fbc19f264ull && fs->si.ntex>0 && (r[0x4D8]&1)){
      u32 bsrc, bdst, bsrca, bdsta;
      if(r[0x4B9]){ const u32* b=&r[0x780]; bsrc=b[2]; bdst=b[3]; bsrca=b[5]? b[5] : b[2]; bdsta=b[6]? b[6] : b[3]; }
      else { bsrc=r[0x4D1]; bdst=r[0x4D2]; bsrca=r[0x4D4]; bdsta=r[0x4D6]; }
      if(blend_factor(bsrc)==GL_SRC_ALPHA && blend_factor(bdst)==GL_ONE_MINUS_SRC_ALPHA){
        u32 tcb=r[0x982]; u64 tic_base=((u64)r[0x55D]<<32)|r[0x55E];
        u32 handle=sh_tex_handle(4,tcb,&fs->si.tex[0]);
        u32 tic[8]; gmem_read(tic_base+(handle&0xFFFFF)*32ull,tic,32);
        Tex* s0=tex_from_tic(tic);
        if(s0 && s0->is_rt && !s0->f.depth && s0->target==GL_TEXTURE_2D && s0->w==vt->w && s0->h==vt->h){
          /* build 20: the exact fix replaces the blend multiplication. The chain is now measured, not hypothesized:
             the frozen RT's stored bytes ARE the correct display-referred image (its tex dump is a clean correctly-
             exposed frame of the scene, mean 151-168), the veiled frame is that image sRGB-ENCODED one more time on
             write (encode(0.595..0.662) = 204..209, the measured full-veil mean), the blend-halved stopgap showed
             0.5*B (76..84, the dimmed screenshot) and a control frame measures 156, i.e. B itself. E(B) vs B is a
             per-pixel curve, so no constant factor can undo it; the one wrong step is the write-time encode, and it
             belongs to this draw alone. Skip it here and the composite stores B: veil gone, per-pixel exact, no
             factor, no alpha touched. SWR_VEIL_FIX=0 disables. */
          g_vsrgb=glIsEnabled(GL_FRAMEBUFFER_SRGB)? 1 : 0;
          if(g_vsrgb) glDisable(GL_FRAMEBUFFER_SRGB);
          g_vdim_pend=1;
          if(vsaid<4){ vsaid++; LOG("gpu: veil fix: sRGB write off for the frozen composite into %llx at frame %u (SWR_VEIL_FIX=0 disables)\n",(unsigned long long)vt->gva,g_frame); }
        } } }
  }
  g_tm[TM_BUF]+=plat_ns()-tb0_; tb0_=plat_ns();
  GLenum mode=topo(topology);
  if(topology==7 || topology==8 || topology==9){ mode=GL_TRIANGLE_FAN; if(topology==7) mode=GL_TRIANGLES; if(topology==8) mode=GL_TRIANGLE_STRIP; }   /* quad strip = tri strip */
  if(indexed){
    u32 fmt=r[0x5F6]; u32 isz= fmt==0? 1 : fmt==1? 2 : 4; u64 ia=((u64)r[0x5F2]<<32)|r[0x5F3];
    u64 ilen=((u64)first+count)*isz; u8* src=NULL;   /* 64-bit: first+count can wrap */
    if(topology==7){ src=gmem_ptr(ia,ilen); if(!src){ if(g_stage_cap<ilen){ u8* nb=realloc(g_stage_buf,ilen); if(!nb) return; g_stage_buf=nb; g_stage_cap=ilen; } gmem_read(ia,g_stage_buf,ilen); src=g_stage_buf; } }
    glBindBuffer(GL_ELEMENT_ARRAY_BUFFER,g_ibuf);
    GLenum it= isz==1? GL_UNSIGNED_BYTE : isz==2? GL_UNSIGNED_SHORT : GL_UNSIGNED_INT;
    if(topology==7){ /* quads -> tris */
      u32 nq=count/4; u32* idx=malloc((size_t)nq*6*4); if(!idx) return;
      for(u32 k=0;k<nq;k++){ u32 v[4]; for(int j=0;j<4;j++){ u64 o=((u64)first+(u64)k*4+j)*isz; v[j]= isz==1? src[o] : isz==2? *(u16*)(src+o) : *(u32*)(src+o); }
        u32 t6[6]={v[0],v[1],v[2],v[0],v[2],v[3]}; memcpy(idx+k*6,t6,24); }
      glBufferData(GL_ELEMENT_ARRAY_BUFFER,(GLsizeiptr)nq*24,idx,GL_STREAM_DRAW); free(idx);
      glDrawElementsInstancedBaseVertexBaseInstance(GL_TRIANGLES,nq*6,GL_UNSIGNED_INT,0,instances,(GLint)base_vertex,base_instance);
    } else {
      buf_cached(GL_ELEMENT_ARRAY_BUFFER,ia+(u64)first*isz,(u64)count*isz);   /* just this draw's range */
      int cap=dlg_capture_begin(r,vs,mode,(int)topology,1,first,count,base_vertex,instances);
      glDrawElementsInstancedBaseVertexBaseInstance(mode,count,it,(void*)0,instances,(GLint)base_vertex,base_instance);
      if(cap) dlg_capture_end();
    }
  } else {
    if(topology==7){ u32 nq=count/4; u32* idx=malloc((size_t)nq*24+4); for(u32 k=0;k<nq;k++){ u32 b=first+k*4; u32 t6[6]={b,b+1,b+2,b,b+2,b+3}; memcpy(idx+k*6,t6,24); }
      glBindBuffer(GL_ELEMENT_ARRAY_BUFFER,g_ibuf); glBufferData(GL_ELEMENT_ARRAY_BUFFER,(GLsizeiptr)nq*24,idx,GL_STREAM_DRAW); free(idx);
      glDrawElementsInstancedBaseVertexBaseInstance(GL_TRIANGLES,nq*6,GL_UNSIGNED_INT,0,instances,0,base_instance); }
    else { int cap=dlg_capture_begin(r,vs,mode,(int)topology,0,first,count,0,instances);
      glDrawArraysInstancedBaseInstance(mode,first,count,instances,base_instance);
      if(cap) dlg_capture_end(); }
  }
  g_tm[TM_DRAW]+=plat_ns()-tb0_;
  if(g_vdim_pend){ g_vdim_pend=0;   /* re-enable the write-time encode for every other draw */
    if(g_vsrgb) glEnable(GL_FRAMEBUFFER_SRGB); }
  tr_draw(ch,vs,fs,code+r[0x801+1*0x10],(r[0x800+5*0x10]&1)? code+r[0x801+5*0x10] : 0,indexed,topology,count,instances);
}

void r3d_clear_gl(GpuChannel* ch, u32 v){ state_dirty(); g_tmap_gen++;
  u32* r=ch->r3d; st_clears++;
  u32 rt=(v>>6)&15;
  g_clear_layer=(int)((v>>10)&0x7FF); bind_framebuffer(ch); g_clear_layer=-1;
  if(r[0x43E]&0x10 && (r[0x380]&1)){ u32 xs=r[0x381], ys=r[0x382]; glEnable(GL_SCISSOR_TEST); glScissorIndexed(0,(GLint)((xs&0xFFFF)*g_scale),(GLint)((ys&0xFFFF)*g_scale),(GLsizei)(((xs>>16)-(xs&0xFFFF))*g_scale+0.5f),(GLsizei)(((ys>>16)-(ys&0xFFFF))*g_scale+0.5f)); }
  else glDisable(GL_SCISSOR_TEST);
  if(v&0x3C){ Tex* t= rt<8? g_rt[rt] : NULL;
    if(!t && rt<8){ /* clear targets an RT that isn't bound (Kirby does this): clear the texture directly */
      u32* q=&r[0x200+rt*0x10]; u64 a=((u64)q[0]<<32)|q[1];
      if(a && q[2] && q[3] && q[4]){ Tex* ct=rt_texture(a,q[2],q[3],q[4],q[5],0);
        static PFNGLCLEARTEXIMAGEPROC p_cti; if(!p_cti) p_cti=(PFNGLCLEARTEXIMAGEPROC)backend_gl_proc("glClearTexImage");
        if(ct && p_cti && !ct->f.depth){ float cc[4]; memcpy(cc,&r[0x360],16);
          if(ct->f.is_int){ GLuint ui[4]={(GLuint)cc[0],(GLuint)cc[1],(GLuint)cc[2],(GLuint)cc[3]}; p_cti(ct->id,0,ct->f.fmt,GL_UNSIGNED_INT,ui); }
          else p_cti(ct->id,0,GL_RGBA,GL_FLOAT,cc);
          ct->wgen++; ct->wtick=++g_wtick; static int said; if(!said){ said=1; LOG("gpu: clear of a RT outside the active list: cleared directly\n"); } } } }
    /* single float RT with color + depth (+stencil): one glClear so the driver can fast clear it all at once */
    if(t && rt==0 && g_nrt==1 && !t->f.is_int && (v&0x3C)==0x3C && (v&1) && g_zt && !getenv("SWR_NO_CLEARMERGE")){
      float cc[4], dz; memcpy(cc,&r[0x360],16); memcpy(&dz,&r[0x364],4);
      glColorMaski(0,1,1,1,1); glClearColor(cc[0],cc[1],cc[2],cc[3]); glDepthMask(GL_TRUE); glClearDepth((double)dz);
      GLbitfield m=GL_COLOR_BUFFER_BIT|GL_DEPTH_BUFFER_BIT;
      if((v&2) && g_zt->f.fmt==GL_DEPTH_STENCIL){ glStencilMaskSeparate(GL_FRONT_AND_BACK,0xFF); glClearStencil((GLint)r[0x368]); m|=GL_STENCIL_BUFFER_BIT; }
      glClear(m); v&=~3u; t=NULL; }
    if(t){ glColorMaski(rt,(v>>2)&1,(v>>3)&1,(v>>4)&1,(v>>5)&1); float cc[4]; memcpy(cc,&r[0x360],16);
      if(t->f.is_int){ GLuint ui[4]={(GLuint)cc[0],(GLuint)cc[1],(GLuint)cc[2],(GLuint)cc[3]}; glClearBufferuiv(GL_COLOR,rt,ui); }
      else glClearBufferfv(GL_COLOR,rt,cc); } }
  if(g_tr_on && g_tr_n<6000){ g_tr_n++; float cc[4]; memcpy(cc,&r[0x360],16); char nm[40]; Tex* t= rt<8? g_rt[rt] : NULL;
    { float dz; memcpy(&dz,&r[0x364],4); trace_note("#%d CLEAR rt%u %llx mask=%x color=(%.2f,%.2f,%.2f,%.2f) depth=%.9g z=%llx\n",g_tr_n,rt,(unsigned long long)(t?t->gva:0),v&0x3F,cc[0],cc[1],cc[2],cc[3],dz,(unsigned long long)(g_zt?g_zt->gva:0)); }
    if(v&0x3C){ tr_thumb(t,nm); trace_note("  result: %s\n",nm); } }
  if((v&3) && g_zt){ float dz; memcpy(&dz,&r[0x364],4); glDepthMask(GL_TRUE); glStencilMaskSeparate(GL_FRONT_AND_BACK,0xFF);
    if((v&3)==3 && g_zt->f.fmt==GL_DEPTH_STENCIL) glClearBufferfi(GL_DEPTH_STENCIL,0,dz,(GLint)r[0x368]);
    else if(v&1) glClearBufferfv(GL_DEPTH,0,&dz); else { GLint s=(GLint)r[0x368]; glClearBufferiv(GL_STENCIL,0,&s); } }
}

/* ============================================================ present */
static GLuint g_blit_prog, g_cpu_tex; static int g_cpu_w, g_cpu_h;
/* Final scale to the window when the game image is larger (resolution > 1): one bilinear tap per pixel skips
   source pixels and moving detail shimmers. Average a 4x4 grid of bilinear taps over each pixel's footprint
   instead (covers every source pixel up to 8 texels per pixel). At 1:1 or upscaling it is a single tap. */
static GLuint g_down_prog; static GLint g_down_xf=-1, g_down_px=-1;
/* px.z = 1: anti-aliasing (ini antialiasing=1), FXAA 3.11 quality (12 taps of edge search) on the game image's own
   texels, on the gamma-encoded values as FXAA expects; only where no supersampling already averages the image */
int g_opt_aa;
/* px.w > 0: sharpening (ini sharpening=1..100), contrast-adaptive like AMD CAS: each pixel minus a share of its four
   neighbours, the share scaled down where the neighbourhood is already near black or white, so no halos or clipping.
   Neighbours one window pixel away (the picture as it is shown, after downscale or FXAA) */
int g_opt_sharp;
static const char* DOWN_FS="#version 430 core\nin vec2 uv; out vec4 o; layout(binding=0) uniform sampler2D t; uniform vec4 px;\n"
  "float L(vec2 p){ return dot(texture(t,p).rgb,vec3(0.299,0.587,0.114)); }\n"
  "vec3 fxaa(vec2 uv){ vec2 rc=1.0/vec2(textureSize(t,0)); vec3 rgbM=texture(t,uv).rgb; float M=dot(rgbM,vec3(0.299,0.587,0.114));\n"
  " float N=L(uv+vec2(0,-rc.y)), S=L(uv+vec2(0,rc.y)), E=L(uv+vec2(rc.x,0)), W=L(uv+vec2(-rc.x,0));\n"
  " float mx=max(max(N,W),max(E,max(S,M))), mn=min(min(N,W),min(E,min(S,M))), range=mx-mn;\n"
  " if(range<max(0.0312,mx*0.125)) return rgbM;\n"
  " float NW=L(uv+vec2(-rc.x,-rc.y)), NE=L(uv+vec2(rc.x,-rc.y)), SW=L(uv+vec2(-rc.x,rc.y)), SE=L(uv+vec2(rc.x,rc.y));\n"
  " float NS=N+S, WE=W+E, subNSWE=NS+WE, eH1=-2.0*M+NS, eV1=-2.0*M+WE, NESE=NE+SE, NWNE=NW+NE, eH2=-2.0*E+NESE, eV2=-2.0*N+NWNE;\n"
  " float NWSW=NW+SW, SWSE=SW+SE, eH4=abs(eH1)*2.0+abs(eH2), eV4=abs(eV1)*2.0+abs(eV2), eH3=-2.0*W+NWSW, eV3=-2.0*S+SWSE;\n"
  " float eH=abs(eH3)+eH4, eV=abs(eV3)+eV4; bool horz=eH>=eV; float len=horz? rc.y : rc.x;\n"
  " float subA=subNSWE*2.0+NWSW+NESE; if(!horz){ N=W; S=E; } float subB=subA*(1.0/12.0)-M;\n"
  " float gN=N-M, gS=S-M, lNN=N+M, lSS=S+M; bool pairN=abs(gN)>=abs(gS); float grad=max(abs(gN),abs(gS)); if(pairN) len=-len;\n"
  " float subC=clamp(abs(subB)/range,0.0,1.0); vec2 posB=uv; vec2 off=horz? vec2(rc.x,0.0) : vec2(0.0,rc.y);\n"
  " if(!horz) posB.x+=len*0.5; else posB.y+=len*0.5; vec2 pN=posB-off, pP=posB+off; float subD=-2.0*subC+3.0, subE=subC*subC;\n"
  " if(!pairN) lNN=lSS; float gsc=grad*0.25, MM=M-lNN*0.5, subF=subD*subE; bool mLT0=MM<0.0;\n"
  " float eN=L(pN)-lNN*0.5, eP=L(pP)-lNN*0.5; bool dN=abs(eN)>=gsc, dP=abs(eP)>=gsc;\n"
  " const float st[11]=float[](1.5,2.0,2.0,2.0,2.0,4.0,8.0,8.0,8.0,8.0,8.0);\n"
  " for(int i=0;i<11 && !(dN&&dP);i++){ if(!dN){ pN-=off*st[i]; eN=L(pN)-lNN*0.5; dN=abs(eN)>=gsc; } if(!dP){ pP+=off*st[i]; eP=L(pP)-lNN*0.5; dP=abs(eP)>=gsc; } }\n"
  " float dstN= horz? uv.x-pN.x : uv.y-pN.y, dstP= horz? pP.x-uv.x : pP.y-uv.y;\n"
  " bool goodN=(eN<0.0)!=mLT0, goodP=(eP<0.0)!=mLT0; float spanLen=dstP+dstN; bool dirN=dstN<dstP; float dst=min(dstN,dstP);\n"
  " bool good=dirN? goodN : goodP; float subG=subF*subF, pxOff=dst*(-1.0/spanLen)+0.5, subH=subG*0.75;\n"
  " float o2=max(good? pxOff : 0.0,subH); vec2 p=uv; if(!horz) p.x+=o2*len; else p.y+=o2*len; return texture(t,p).rgb; }\n"
  "vec3 cas(vec3 c,vec3 n,vec3 s,vec3 e,vec3 w,float k){ vec3 mn=min(c,min(min(n,s),min(e,w))), mx=max(c,max(max(n,s),max(e,w)));\n"
  " vec3 a=sqrt(clamp(min(mn,1.0-mx)/max(mx,vec3(1e-4)),0.0,1.0)); vec3 wt=-a*mix(0.125,0.2,k); return clamp((c+(n+s+e+w)*wt)/(1.0+4.0*wt),0.0,1.0); }\n"
  "vec3 pick(vec2 p){ vec2 r=px.xy*vec2(textureSize(t,0)); if(max(r.x,r.y)<=1.05) return texture(t,p).rgb;\n"
  " vec3 c=vec3(0.0); for(int j=0;j<4;j++) for(int i=0;i<4;i++) c+=texture(t,p+((vec2(i,j)+0.5)*0.25-0.5)*px.xy).rgb; return c*(1.0/16.0); }\n"
  "void main(){ vec2 r=px.xy*vec2(textureSize(t,0)); bool one=max(r.x,r.y)<=1.05;\n"
  " vec3 c= one&&px.z>0.5? fxaa(uv) : pick(uv);\n"
  " if(px.w>0.0){ vec2 d=one? 1.0/vec2(textureSize(t,0)) : px.xy;\n"
  "  vec3 n=texture(t,uv+vec2(0,-d.y)).rgb, s=texture(t,uv+vec2(0,d.y)).rgb, e=texture(t,uv+vec2(d.x,0)).rgb, w=texture(t,uv+vec2(-d.x,0)).rgb;\n"
  "  c=cas(c,n,s,e,w,px.w); }\n"
  " o=vec4(c,1.0); }";
static GLuint g_last_present_tex; static int g_last_flip, g_last_w, g_last_h; static int g_last_is_rt;
static const char* BLIT_VS_ES="#version 310 es\nprecision highp float;\nout vec2 uv; uniform vec4 xf; void main(){ vec2 p=vec2(float(gl_VertexID&1)*2.0-1.0,float(gl_VertexID>>1)*2.0-1.0); uv=(p*0.5+0.5)*xf.zw+xf.xy; gl_Position=vec4(p,0.0,1.0); }";
static const char* BLIT_FS_ES="#version 310 es\nprecision highp float;\nin vec2 uv; out vec4 o; layout(binding=0) uniform highp sampler2D t; void main(){ o=vec4(texture(t,uv).rgb,1.0); }";
static const char* BLIT_VS="#version 430 core\nout vec2 uv; uniform vec4 xf; void main(){ vec2 p=vec2((gl_VertexID&1)*2.0-1.0,(gl_VertexID>>1)*2.0-1.0); uv=(p*0.5+0.5)*xf.zw+xf.xy; gl_Position=vec4(p,0.0,1.0); }";
static const char* BLIT_FS="#version 430 core\nin vec2 uv; out vec4 o; layout(binding=0) uniform sampler2D t; void main(){ o=vec4(texture(t,uv).rgb,1.0); }";
volatile i32 g_vi_crop[4]; volatile u32 g_vi_transform;   /* crop/transform from QueueBuffer */
#ifdef _WIN32
/* ============================================================ F7 recorder
   each presented frame gets converted to NV12 (BT.709) on the GPU at window size, same letterboxing as on
   screen. read back through a PBO two frames later so the GPU thread never waits. Windows does the H.264
   encode on its own thread */
extern volatile int g_rec_toggle; extern void backend_rec_state(int on);
extern int rec_open(const wchar_t* path, int w, int h, int fps); extern void rec_frame(const u8* nv12, i64 t100, i64 dur100); extern void rec_close(void);
#define REC_N 3
extern volatile int g_vt_on; extern int g_opt_rec_fps; extern u64 guest_ns(void); static u64 g_rec_n, g_rec_vt0, g_rec_lastts;
static int g_rec_on, g_rec_w, g_rec_h; static u64 g_rec_t0, g_rec_last; static u32 g_rec_k; static u64 g_rec_out, g_rec_base; static int g_rec_have;
static GLuint g_rec_fbo[2], g_rec_tex[2], g_rec_prog[2], g_rec_pbo[REC_N]; static GLsync g_rec_sync[REC_N]; static u64 g_rec_ts[REC_N];
static PFNGLMAPBUFFERRANGEPROC p_rmap; static PFNGLUNMAPBUFFERPROC p_runmap; static PFNGLFENCESYNCPROC p_rfs; static PFNGLCLIENTWAITSYNCPROC p_rcws; static PFNGLDELETESYNCPROC p_rds;
static const char* REC_VS="#version 430 core\nout vec2 uv; uniform vec4 xf; void main(){ vec2 p=vec2((gl_VertexID&1)*2.0-1.0,(gl_VertexID>>1)*2.0-1.0); vec2 q=p*0.5+0.5; q.y=1.0-q.y; uv=q*xf.zw+xf.xy; gl_Position=vec4(p,0.0,1.0); }";
static const char* REC_FS_Y="#version 430 core\nin vec2 uv; out vec4 o; layout(binding=0) uniform sampler2D t; void main(){ vec3 c=clamp(texture(t,uv).rgb,0.0,1.0); o=vec4(16.0/255.0+dot(c,vec3(0.2126,0.7152,0.0722))*(219.0/255.0)); }";
static const char* REC_FS_UV="#version 430 core\nin vec2 uv; out vec4 o; layout(binding=0) uniform sampler2D t; void main(){ vec3 c=clamp(texture(t,uv).rgb,0.0,1.0);\n"
  " o=vec4(128.0/255.0+dot(c,vec3(-0.1146,-0.3854,0.5))*(224.0/255.0), 128.0/255.0+dot(c,vec3(0.5,-0.4542,-0.0458))*(224.0/255.0), 0.0, 0.0); }";

static void rec_gl_free(void){
  for(int i=0;i<REC_N;i++){ if(g_rec_sync[i]){ p_rds(g_rec_sync[i]); g_rec_sync[i]=0; } }
  glDeleteBuffers(REC_N,g_rec_pbo); glDeleteFramebuffers(2,g_rec_fbo); glDeleteTextures(2,g_rec_tex); memset(g_rec_pbo,0,sizeof g_rec_pbo); memset(g_rec_fbo,0,sizeof g_rec_fbo); memset(g_rec_tex,0,sizeof g_rec_tex); }

static void rec_start(void){
  if(!p_rmap){ p_rmap=(PFNGLMAPBUFFERRANGEPROC)backend_gl_proc("glMapBufferRange"); p_runmap=(PFNGLUNMAPBUFFERPROC)backend_gl_proc("glUnmapBuffer");
    p_rfs=(PFNGLFENCESYNCPROC)backend_gl_proc("glFenceSync"); p_rcws=(PFNGLCLIENTWAITSYNCPROC)backend_gl_proc("glClientWaitSync"); p_rds=(PFNGLDELETESYNCPROC)backend_gl_proc("glDeleteSync"); }
  if(!p_rmap || !p_runmap || !p_rfs || !p_rcws || !p_rds){ WARN("recorder: the video driver lacks the required features\n"); return; }
  if(!g_rec_prog[0]){ GLuint v=compile(GL_VERTEX_SHADER,REC_VS,NULL,0);
    g_rec_prog[0]=link2(v,compile(GL_FRAGMENT_SHADER,REC_FS_Y,NULL,0),0); g_rec_prog[1]=link2(compile(GL_VERTEX_SHADER,REC_VS,NULL,0),compile(GL_FRAGMENT_SHADER,REC_FS_UV,NULL,0),0); }
  int ww,wh; backend_window_size(&ww,&wh); g_rec_w=ww&~3; g_rec_h=wh&~3;
  if(g_rec_w<64 || g_rec_h<64 || !g_rec_prog[0] || !g_rec_prog[1]) return;
  wchar_t dir[MAX_PATH], path[MAX_PATH]; GetModuleFileNameW(NULL,dir,MAX_PATH); wchar_t* sl=wcsrchr(dir,L'\\'); wchar_t name[128]=L"game";
  if(sl){ wcsncpy(name,sl+1,127); name[127]=0; wchar_t* dot=wcsrchr(name,L'.'); if(dot) *dot=0; sl[1]=0; } else dir[0]=0;
  wcscat(dir,L"recordings"); CreateDirectoryW(dir,NULL);
  SYSTEMTIME st; GetLocalTime(&st);
  _snwprintf(path,MAX_PATH,L"%ls\\%ls_%04d-%02d-%02d_%02d-%02d-%02d.mp4",dir,name,st.wYear,st.wMonth,st.wDay,st.wHour,st.wMinute,st.wSecond);
  if(!rec_open(path,g_rec_w,g_rec_h,g_opt_rec_fps)) return;
  glGenTextures(2,g_rec_tex); glGenFramebuffers(2,g_rec_fbo);
  for(int i=0;i<2;i++){ glBindTexture(GL_TEXTURE_2D,g_rec_tex[i]); glTexStorage2D(GL_TEXTURE_2D,1,i? GL_RG8 : GL_R8,i? g_rec_w/2 : g_rec_w,i? g_rec_h/2 : g_rec_h);
    glBindFramebuffer(GL_FRAMEBUFFER,g_rec_fbo[i]); glFramebufferTexture2D(GL_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,g_rec_tex[i],0); }
  glGenBuffers(REC_N,g_rec_pbo);
  for(int i=0;i<REC_N;i++){ glBindBuffer(GL_PIXEL_PACK_BUFFER,g_rec_pbo[i]); glBufferData(GL_PIXEL_PACK_BUFFER,(GLsizeiptr)g_rec_w*g_rec_h*3/2,NULL,GL_STREAM_READ); g_rec_sync[i]=0; }
  glBindBuffer(GL_PIXEL_PACK_BUFFER,0); glBindFramebuffer(GL_FRAMEBUFFER,0);
  g_rec_t0=plat_ns(); g_rec_last=0; g_rec_k=0; g_rec_on=1; g_rec_n=0; g_rec_out=0; g_rec_base=0; g_rec_have=0; backend_rec_state(1);
  { extern void vt_set(int); extern volatile int g_vt_on; extern volatile int g_rec_active; g_rec_active=1; vt_set(1); g_rec_vt0=guest_ns(); g_rec_lastts=0; if(g_vt_on) LOG("recorder: smooth mode (the game runs in slow motion if the PC can't keep up; the video comes out at a steady %d FPS)\n",g_opt_rec_fps); } }

/* PBO from REC_N-1 frames ago: hand it over if it's ready, otherwise skip (never wait) */
static void rec_drain(int all){
  for(u32 n=0;n<REC_N;n++){ u32 i=(g_rec_k+n)%REC_N; if(!g_rec_sync[i]) continue;
    GLenum r=p_rcws(g_rec_sync[i],0,all? 2000000000ull : 0); if(r!=GL_ALREADY_SIGNALED && r!=GL_CONDITION_SATISFIED){ if(all){ p_rds(g_rec_sync[i]); g_rec_sync[i]=0; continue; } else return; }
    p_rds(g_rec_sync[i]); g_rec_sync[i]=0;
    glBindBuffer(GL_PIXEL_PACK_BUFFER,g_rec_pbo[i]); size_t n12=(size_t)g_rec_w*g_rec_h*3/2;
    const u8* p=(const u8*)p_rmap(GL_PIXEL_PACK_BUFFER,0,(GLsizeiptr)n12,GL_MAP_READ_BIT);
    if(p){ /* constant-fps output: output frame k sits at k/fps. each captured frame covers its guest time up to the
         next one, so it gets repeated or dropped. weird clock jumps are clamped */
      u64 per=1000000000ull/(u64)(g_opt_rec_fps>0? g_opt_rec_fps : 60);
      u64 ts=g_rec_ts[i];
      if(g_rec_out==0 && !g_rec_have){ g_rec_base=ts; }
      u64 rel= ts>g_rec_base? ts-g_rec_base : 0;
      u64 want=rel/per+1;                                   /* output frames that should exist up to this one */
      if(g_rec_have && want>g_rec_out+30){ g_rec_base+= (want-(g_rec_out+1))*per; want=g_rec_out+1; }   /* > 0.5s jump: emit one frame */
      if(!g_rec_have) want= want>g_rec_out? want : g_rec_out+1;
      u64 fps=(u64)(g_opt_rec_fps>0? g_opt_rec_fps : 60); while(g_rec_out<want){ rec_frame(p,(i64)(g_rec_out*10000000ull/fps),(i64)((g_rec_out+1)*10000000ull/fps-g_rec_out*10000000ull/fps)); g_rec_out++; }
      g_rec_have=1; p_runmap(GL_PIXEL_PACK_BUFFER); }
    glBindBuffer(GL_PIXEL_PACK_BUFFER,0); } }

static void rec_stop(void){ if(!g_rec_on) return; rec_drain(1); rec_close(); rec_gl_free(); g_rec_on=0; backend_rec_state(0); { extern void vt_set(int); extern volatile int g_rec_active; vt_set(0); g_rec_active=0; } }
volatile int g_rec_exit;   /* at exit: 1 = finalize, 2 = done */
void gpu_gl_rec_finish(void){ if(!g_rec_on) return; g_rec_exit=1; u64 t0=plat_ns(); while(g_rec_exit!=2 && plat_ns()-t0<4000000000ull) plat_sleep_ns(10000000); }

static void rec_capture(GLuint tex, const float* xf, int tw, int th){
  if(g_rec_toggle){ g_rec_toggle=0; if(g_rec_on) rec_stop(); else rec_start(); }
  if(!g_rec_on) return;
  u64 now=plat_ns(); if(!g_vt_on && g_rec_last && now-g_rec_last<15500000ull) return;   /* max 60/s (smooth mode: every real frame) */
  g_rec_last=now;
  rec_drain(0);
  u32 i=g_rec_k%REC_N; if(g_rec_sync[i]){ if(!g_vt_on) return; rec_drain(1); }   /* smooth mode never drops */
  int dw=g_rec_w, dh=g_rec_w*th/(tw?tw:1); if(dh>g_rec_h){ dh=g_rec_h; dw=g_rec_h*tw/(th?th:1); } dw&=~1; dh&=~1;
  int ox=((g_rec_w-dw)/2)&~1, oy=((g_rec_h-dh)/2)&~1;
  glDisable(GL_SCISSOR_TEST); glDisable(GL_BLEND); glDisable(GL_FRAMEBUFFER_SRGB);
  glActiveTexture(GL_TEXTURE0); glBindTexture(GL_TEXTURE_2D,tex); glBindSampler(0,0);
  for(int k=0;k<2;k++){ int sx= k? 2 : 1;
    glBindFramebuffer(GL_FRAMEBUFFER,g_rec_fbo[k]); { GLenum b=GL_COLOR_ATTACHMENT0; glDrawBuffers(1,&b); }
    glViewport(0,0,g_rec_w/sx,g_rec_h/sx);
    if(k) glClearColor(128.0f/255,128.0f/255,0,0); else glClearColor(16.0f/255,0,0,0); glClear(GL_COLOR_BUFFER_BIT);
    glViewport(ox/sx,oy/sx,dw/sx,dh/sx);
    glUseProgram(g_rec_prog[k]); glUniform4fv(glGetUniformLocation(g_rec_prog[k],"xf"),1,xf);
    glBindVertexArray(g_scratch_vao); glDrawArrays(GL_TRIANGLE_STRIP,0,4); }
  glBindBuffer(GL_PIXEL_PACK_BUFFER,g_rec_pbo[i]); glPixelStorei(GL_PACK_ALIGNMENT,1);
  glBindFramebuffer(GL_READ_FRAMEBUFFER,g_rec_fbo[0]); glReadPixels(0,0,g_rec_w,g_rec_h,GL_RED,GL_UNSIGNED_BYTE,(void*)0);
  glBindFramebuffer(GL_READ_FRAMEBUFFER,g_rec_fbo[1]); glReadPixels(0,0,g_rec_w/2,g_rec_h/2,GL_RG,GL_UNSIGNED_BYTE,(void*)(size_t)((size_t)g_rec_w*g_rec_h));
  glBindBuffer(GL_PIXEL_PACK_BUFFER,0); glPixelStorei(GL_PACK_ALIGNMENT,4);
  g_rec_sync[i]=p_rfs(GL_SYNC_GPU_COMMANDS_COMPLETE,0); { u64 ts= g_vt_on? guest_ns()-g_rec_vt0 : now-g_rec_t0; if(g_rec_n && ts<g_rec_lastts) ts=g_rec_lastts; g_rec_lastts=ts; g_rec_ts[i]=ts; } g_rec_n++; g_rec_k++;
  glBindFramebuffer(GL_FRAMEBUFFER,0); glUseProgram(g_blit_prog); }
#else
static void rec_capture(GLuint tex, const float* xf, int tw, int th){ (void)tex; (void)xf; (void)tw; (void)th; }

void gpu_gl_rec_finish(void){}
#endif
/* ============================================================ F8 full-res screenshot (png)
   GPU copies the frame into a PBO, we map it a frame or two later and a worker thread writes the png */
volatile int g_shot8_req;
static GLuint g_s8_fbo, g_s8_tex, g_s8_pbo; static GLsync g_s8_sync; static int g_s8_w, g_s8_h, g_s8_tw, g_s8_th;
static PFNGLMAPBUFFERRANGEPROC p_s8map; static PFNGLUNMAPBUFFERPROC p_s8unmap; static PFNGLFENCESYNCPROC p_s8fs; static PFNGLCLIENTWAITSYNCPROC p_s8cws; static PFNGLDELETESYNCPROC p_s8ds;
typedef struct { u8* px; int w, h; char path[320]; } S8Job;
static u32 s8_crc_tab[256];

static u32 s8_crc(u32 c, const u8* d, size_t n){ if(!s8_crc_tab[1]) for(u32 i=0;i<256;i++){ u32 k=i; for(int j=0;j<8;j++) k= (k&1)? 0xEDB88320u^(k>>1) : k>>1; s8_crc_tab[i]=k; }
  c=~c; for(size_t i=0;i<n;i++) c=s8_crc_tab[(c^d[i])&255]^(c>>8); return ~c; }

static void s8_be32(u8* p, u32 v){ p[0]=(u8)(v>>24); p[1]=(u8)(v>>16); p[2]=(u8)(v>>8); p[3]=(u8)v; }

static void s8_chunk(FILE* f, const char* t, const u8* d, u32 n){ u8 h[8]; s8_be32(h,n); memcpy(h+4,t,4); fwrite(h,1,8,f); if(n) fwrite(d,1,n,f);
  u32 c=s8_crc(0,(const u8*)t,4); c=s8_crc(c,d,n); u8 cc[4]; s8_be32(cc,c); fwrite(cc,1,4,f); }

/* RGB png, Sub filter per row, stored (uncompressed) deflate. fast, ~3 bytes/px */
static void s8_thread(void* arg){
  S8Job* j=(S8Job*)arg; int w=j->w, h=j->h; size_t row=(size_t)w*3+1, raw=row*h;
  u8* r=malloc(raw); if(!r){ free(j->px); free(j); return; }
  for(int y=0;y<h;y++){ const u8* s=j->px+(size_t)(h-1-y)*w*4; u8* o=r+(size_t)y*row; o[0]=1; u8 pr=0,pg=0,pb=0;
    for(int x=0;x<w;x++){ u8 R=s[x*4],G=s[x*4+1],B=s[x*4+2]; o[1+x*3]=(u8)(R-pr); o[2+x*3]=(u8)(G-pg); o[3+x*3]=(u8)(B-pb); pr=R; pg=G; pb=B; } }
  free(j->px);
  size_t nb=(raw+65534)/65535; size_t zn=2+raw+nb*5+4; u8* z=malloc(zn);
  if(z){ size_t o=0; z[o++]=0x78; z[o++]=0x01; u32 a=1,b=0;
    for(size_t i=0;i<raw;i+=65535){ size_t n=raw-i; if(n>65535) n=65535; z[o++]= (i+n>=raw)? 1 : 0; z[o++]=(u8)n; z[o++]=(u8)(n>>8); z[o++]=(u8)~n; z[o++]=(u8)(~n>>8);
      memcpy(z+o,r+i,n); o+=n; for(size_t k=0;k<n;k++){ a=(a+r[i+k])%65521u; b=(b+a)%65521u; } }
    s8_be32(z+o,(b<<16)|a); o+=4;
    FILE* f=fopen(j->path,"wb");
    if(f){ static const u8 sig[8]={0x89,'P','N','G',13,10,26,10}; fwrite(sig,1,8,f);
      u8 ih[13]; s8_be32(ih,(u32)w); s8_be32(ih+4,(u32)h); ih[8]=8; ih[9]=2; ih[10]=0; ih[11]=0; ih[12]=0; s8_chunk(f,"IHDR",ih,13);
      s8_chunk(f,"IDAT",z,(u32)o); s8_chunk(f,"IEND",NULL,0); fclose(f); LOG("F8 screenshot: %s (%dx%d)\n",j->path,w,h); }
    else WARN("F8 screenshot: could not write %s\n",j->path);
    free(z); }
  free(r); free(j); }

static void shot8_poll(void){
  if(!g_s8_sync) return;
  GLenum st=p_s8cws(g_s8_sync,0,0); if(st!=GL_ALREADY_SIGNALED && st!=GL_CONDITION_SATISFIED) return;
  p_s8ds(g_s8_sync); g_s8_sync=0;
  size_t n=(size_t)g_s8_w*g_s8_h*4; glBindBuffer(GL_PIXEL_PACK_BUFFER,g_s8_pbo);
  const u8* p=(const u8*)p_s8map(GL_PIXEL_PACK_BUFFER,0,(GLsizeiptr)n,GL_MAP_READ_BIT);
  S8Job* j=calloc(1,sizeof *j);
  if(p && j && (j->px=malloc(n))){ memcpy(j->px,p,n); j->w=g_s8_w; j->h=g_s8_h;
    time_t tt=time(NULL); struct tm* tm=localtime(&tt); static int seq;
    plat_mkdir("captures"); snprintf(j->path,sizeof j->path,"captures/F8_%04d%02d%02d_%02d%02d%02d_%d.png",tm->tm_year+1900,tm->tm_mon+1,tm->tm_mday,tm->tm_hour,tm->tm_min,tm->tm_sec,++seq);
    if(plat_thread(s8_thread,j,4u<<20)){ s8_thread(j); } j=NULL; }
  if(j){ free(j->px); free(j); }
  if(p) p_s8unmap(GL_PIXEL_PACK_BUFFER);
  glBindBuffer(GL_PIXEL_PACK_BUFFER,0); }

static void shot8_capture(GLuint tex, const float* xf, int tw, int th){
  shot8_poll();
  { static int tf; if(!tf){ tf= getenv("SWR_SHOT8_TEST")? 1 : -1; } if(tf>0 && ++tf==40) g_shot8_req=1; }   /* automated test hook */
  if(!g_shot8_req) return;
  { static u64 since; if(g_s8_sync){ u64 now=plat_ns(); if(!since) since=now;
      if(now-since > 30000000000ull){ /* build 26: a fence that never signals used to swallow every later F8 */
        LOG("F8 screenshot: the previous capture's fence never signalled, dropping it and trying this one\n");
        p_s8ds(g_s8_sync); g_s8_sync=0; since=0; }
      else return; } else since=0; }
  g_shot8_req=0;
  LOG("F8 screenshot: capture requested\n");
  if(!p_s8map){ p_s8map=(PFNGLMAPBUFFERRANGEPROC)backend_gl_proc("glMapBufferRange"); p_s8unmap=(PFNGLUNMAPBUFFERPROC)backend_gl_proc("glUnmapBuffer");
    p_s8fs=(PFNGLFENCESYNCPROC)backend_gl_proc("glFenceSync"); p_s8cws=(PFNGLCLIENTWAITSYNCPROC)backend_gl_proc("glClientWaitSync"); p_s8ds=(PFNGLDELETESYNCPROC)backend_gl_proc("glDeleteSync"); }
  if(!p_s8map || !p_s8unmap || !p_s8fs || !p_s8cws || !p_s8ds){ WARN("F8 screenshot: the video driver lacks the required features\n"); return; }
  /* actual size of the shown content (visible part of the texture) */
  int w=(int)(tw*fabsf(xf[2])+0.5f), h=(int)(th*fabsf(xf[3])+0.5f);
  if(w<16||h<16||w>8192||h>8192){ /* build 26: this used to drop the request silently */
    static int said; if(said<6){ said++; WARN("F8 screenshot: picture size %dx%d (texture %dx%d, uv scale %.3f %.3f) is out of range, not captured\n",w,h,tw,th,xf[2],xf[3]); }
    return; }
  if(w!=g_s8_w || h!=g_s8_h){
    if(g_s8_tex){ glDeleteTextures(1,&g_s8_tex); glDeleteFramebuffers(1,&g_s8_fbo); glDeleteBuffers(1,&g_s8_pbo); }
    glGenTextures(1,&g_s8_tex); glBindTexture(GL_TEXTURE_2D,g_s8_tex); glTexStorage2D(GL_TEXTURE_2D,1,GL_RGBA8,w,h);
    glGenFramebuffers(1,&g_s8_fbo); glBindFramebuffer(GL_FRAMEBUFFER,g_s8_fbo); glFramebufferTexture2D(GL_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,g_s8_tex,0);
    glGenBuffers(1,&g_s8_pbo); glBindBuffer(GL_PIXEL_PACK_BUFFER,g_s8_pbo); glBufferData(GL_PIXEL_PACK_BUFFER,(GLsizeiptr)w*h*4,NULL,GL_STREAM_READ); glBindBuffer(GL_PIXEL_PACK_BUFFER,0);
    g_s8_w=w; g_s8_h=h; }
  (void)g_s8_tw; (void)g_s8_th;
  glBindFramebuffer(GL_FRAMEBUFFER,g_s8_fbo); { GLenum b=GL_COLOR_ATTACHMENT0; glDrawBuffers(1,&b); }
  glDisable(GL_SCISSOR_TEST); glDisable(GL_BLEND); glDisable(GL_FRAMEBUFFER_SRGB); glColorMaski(0,1,1,1,1);
  glViewport(0,0,w,h); glUseProgram(g_blit_prog); glActiveTexture(GL_TEXTURE0); glBindTexture(GL_TEXTURE_2D,tex); glBindSampler(0,0);
  glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MIN_FILTER,GL_NEAREST); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MAG_FILTER,GL_NEAREST);
  { static GLint xl=-2; static GLuint xp; if(xl==-2 || xp!=g_blit_prog){ xl=glGetUniformLocation(g_blit_prog,"xf"); xp=g_blit_prog; } glUniform4fv(xl,1,xf); }
  glBindVertexArray(g_scratch_vao); glDrawArrays(GL_TRIANGLE_STRIP,0,4);
  glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MIN_FILTER,GL_LINEAR); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MAG_FILTER,GL_LINEAR);
  glBindBuffer(GL_PIXEL_PACK_BUFFER,g_s8_pbo); glPixelStorei(GL_PACK_ALIGNMENT,4);
  glBindFramebuffer(GL_READ_FRAMEBUFFER,g_s8_fbo); glReadPixels(0,0,w,h,GL_RGBA,GL_UNSIGNED_BYTE,(void*)0);
  glBindBuffer(GL_PIXEL_PACK_BUFFER,0); glBindFramebuffer(GL_FRAMEBUFFER,0);
  g_s8_sync=p_s8fs(GL_SYNC_GPU_COMMANDS_COMPLETE,0); glFlush(); }

/* FSR 1 upscaling ([Graphics] upscaler=fsr): when the picture is enlarged to the window, AMD FidelityFX FSR 1
   (third_party/fsr1, MIT) replaces the bilinear stretch. The visible part is copied to its own texture (crop and flip
   resolved), EASU enlarges it to the window's size, and RCAS sharpens it onto the window ([Graphics] fsr_sharpness).
   Used only when the picture is smaller than the window (resolution below 1, or a bigger window than the game's size). */
#include "fsr1_glsl.inc"
#include "gpu_sampler.inc"
int g_opt_upscaler, g_opt_fsr_sharp=80;
static GLuint g_fsr_easu, g_fsr_rcas, g_fsr_tex[2], g_fsr_fbo[2]; static GLint g_fsr_easu_sz, g_fsr_rcas_k; static int g_fsr_state, g_fsr_w[2], g_fsr_h[2];
static const char FSR_HEAD[]="#version 450 core\n#define A_GPU 1\n#define A_GLSL 1\n";
static const char EASU_PRE[]="#define FSR_EASU_F 1\nlayout(binding=0) uniform sampler2D t;\nuniform vec4 sz;\n"
  "AF4 FsrEasuRF(AF2 p){ return textureGather(t,p,0); }\nAF4 FsrEasuGF(AF2 p){ return textureGather(t,p,1); }\nAF4 FsrEasuBF(AF2 p){ return textureGather(t,p,2); }\n";
static const char EASU_POST[]="out vec4 o;\nvoid main(){ AU4 c0,c1,c2,c3; FsrEasuCon(c0,c1,c2,c3,sz.x,sz.y,sz.x,sz.y,sz.z,sz.w);\n"
  "  AF3 c; FsrEasuF(c,AU2(gl_FragCoord.xy),c0,c1,c2,c3); o=vec4(c,1.0); }\n";
static const char RCAS_PRE[]="#define FSR_RCAS_F 1\nlayout(binding=0) uniform sampler2D t;\nuniform vec4 k;\n"
  "AF4 FsrRcasLoadF(ASU2 p){ return texelFetch(t,p,0); }\nvoid FsrRcasInputF(inout AF1 r,inout AF1 g,inout AF1 b){}\n";
static const char RCAS_POST[]="out vec4 o;\nvoid main(){ AU4 con; FsrRcasCon(con,k.x); AF1 r,g,b;\n"
  "  FsrRcasF(r,g,b,AU2(gl_FragCoord.xy-k.yz),con); o=vec4(r,g,b,1.0); }\n";
static GLuint fsr_prog(const char* pre, const char* post){
  size_t n=strlen(FSR_HEAD)+sizeof FFX_A_GLSL+strlen(pre)+sizeof FFX_FSR1_GLSL+strlen(post)+1; char* s=malloc(n);
  snprintf(s,n,"%s%s%s%s%s",FSR_HEAD,FFX_A_GLSL,pre,FFX_FSR1_GLSL,post);
  char err[2048]; err[0]=0; GLuint fs=compile(GL_FRAGMENT_SHADER,s,err,sizeof err); free(s);
  if(!fs){ WARN("FSR: shader did not compile:\n%s\n",err); return 0; }
  GLuint vs=compile(GL_VERTEX_SHADER,BLIT_VS,NULL,0); return vs? link2(vs,fs,0) : 0; }
static int fsr_target(int i, int w, int h){
  if(g_fsr_tex[i] && g_fsr_w[i]==w && g_fsr_h[i]==h) return 1;
  if(g_fsr_tex[i]) glDeleteTextures(1,&g_fsr_tex[i]); else glGenFramebuffers(1,&g_fsr_fbo[i]);
  glGenTextures(1,&g_fsr_tex[i]); glBindTexture(GL_TEXTURE_2D,g_fsr_tex[i]); glTexStorage2D(GL_TEXTURE_2D,1,GL_RGBA8,w,h);
  glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MIN_FILTER,GL_LINEAR); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MAG_FILTER,GL_LINEAR);
  glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_WRAP_S,GL_CLAMP_TO_EDGE); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_WRAP_T,GL_CLAMP_TO_EDGE);
  glBindFramebuffer(GL_FRAMEBUFFER,g_fsr_fbo[i]); glFramebufferTexture2D(GL_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,g_fsr_tex[i],0);
  g_fsr_w[i]=w; g_fsr_h[i]=h; return glCheckFramebufferStatus(GL_FRAMEBUFFER)==GL_FRAMEBUFFER_COMPLETE; }
/* 1 = drawn onto the window's (ox,oy,dw,dh); 0 = not available, the caller stretches as before */
static int fsr_draw(GLuint tex, const float* xf, int sw, int sh, int ox, int oy, int dw, int dh){
  if(!g_fsr_state){ g_fsr_easu=fsr_prog(EASU_PRE,EASU_POST); g_fsr_rcas= g_fsr_easu? fsr_prog(RCAS_PRE,RCAS_POST) : 0;
    g_fsr_state= g_fsr_easu && g_fsr_rcas? 1 : -1;
    if(g_fsr_state>0){ g_fsr_easu_sz=glGetUniformLocation(g_fsr_easu,"sz"); g_fsr_rcas_k=glGetUniformLocation(g_fsr_rcas,"k"); }
    LOG("upscaling: AMD FSR 1 %s\n",g_fsr_state>0? "ready (EASU + RCAS)" : "not available with this driver: bilinear instead"); }
  if(g_fsr_state<0 || sw<16 || sh<16 || sw>8192 || sh>8192) return 0;
  if(!fsr_target(0,sw,sh) || !fsr_target(1,dw,dh)){ glBindFramebuffer(GL_FRAMEBUFFER,0); return 0; }
  glBindVertexArray(g_scratch_vao); glActiveTexture(GL_TEXTURE0); glBindSampler(0,0);
  /* the visible part on its own, crop and flip resolved */
  glBindFramebuffer(GL_FRAMEBUFFER,g_fsr_fbo[0]); glViewport(0,0,sw,sh); glUseProgram(g_blit_prog); glBindTexture(GL_TEXTURE_2D,tex);
  glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MIN_FILTER,GL_NEAREST); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MAG_FILTER,GL_NEAREST);
  { static GLint xl=-2; static GLuint xp; if(xl==-2 || xp!=g_blit_prog){ xl=glGetUniformLocation(g_blit_prog,"xf"); xp=g_blit_prog; } glUniform4fv(xl,1,xf); }
  glDrawArrays(GL_TRIANGLE_STRIP,0,4);
  glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MIN_FILTER,GL_LINEAR); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MAG_FILTER,GL_LINEAR);
  /* EASU: enlarge to the window's size */
  glBindFramebuffer(GL_FRAMEBUFFER,g_fsr_fbo[1]); glViewport(0,0,dw,dh); glUseProgram(g_fsr_easu); glBindTexture(GL_TEXTURE_2D,g_fsr_tex[0]);
  { float v[4]={(float)sw,(float)sh,(float)dw,(float)dh}; glUniform4fv(g_fsr_easu_sz,1,v); } glDrawArrays(GL_TRIANGLE_STRIP,0,4);
  /* RCAS: sharpen onto the window. Its strength is in stops: 0 = strongest, 2 = mild */
  glBindFramebuffer(GL_FRAMEBUFFER,0); glViewport(ox,oy,dw,dh); glUseProgram(g_fsr_rcas); glBindTexture(GL_TEXTURE_2D,g_fsr_tex[1]);
  { float v[4]={2.0f*(1.0f-(float)g_opt_fsr_sharp/100.0f),(float)ox,(float)oy,0}; glUniform4fv(g_fsr_rcas_k,1,v); } glDrawArrays(GL_TRIANGLE_STRIP,0,4);
  return 1; }

static void shader_scan_diag(void);
/* blit a texture to the window, 16:9 letterboxed. xf = uv transform (crop/flip) */
static void screen_quad(GLuint tex, const float* xf, int tw, int th){
  { static int on=-1; if(on<0) on=getenv("SWR_SHADER_SCAN")!=NULL; if(on) shader_scan_diag(); }
  int ww,wh; backend_window_size(&ww,&wh);
  glBindFramebuffer(GL_FRAMEBUFFER,0); glDisable(GL_SCISSOR_TEST); glDisable(GL_BLEND); glDisable(GL_DEPTH_TEST); glDisable(GL_CULL_FACE); glDisable(GL_STENCIL_TEST);
  glDisable(GL_FRAMEBUFFER_SRGB);
  glBindTexture(GL_TEXTURE_2D,tex); glTexParameteri(GL_TEXTURE_2D,0x8A48,0x8A4A);   /* TEXTURE_SRGB_DECODE = SKIP_DECODE */
  glColorMaski(0,1,1,1,1);
  glViewport(0,0,ww,wh); glClearColor(0,0,0,1); glClear(GL_COLOR_BUFFER_BIT);
  int dw=ww, dh=ww*th/(tw?tw:1); if(dh>wh){ dh=wh; dw=wh*tw/(th?th:1); }
  glViewport((ww-dw)/2,(wh-dh)/2,dw,dh);
  glUseProgram(g_down_prog? g_down_prog : g_blit_prog); g_pipe_on=0; glActiveTexture(GL_TEXTURE0); glBindTexture(GL_TEXTURE_2D,tex); glBindSampler(0,0);
  glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MIN_FILTER,GL_LINEAR); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MAG_FILTER,GL_LINEAR);
  { static const GLint idm[4]={GL_RED,GL_GREEN,GL_BLUE,GL_ALPHA}; glTexParameteriv(GL_TEXTURE_2D,GL_TEXTURE_SWIZZLE_RGBA,idm); }
  int sw=(int)(tw*fabsf_(xf[2])+0.5f), sh=(int)(th*fabsf_(xf[3])+0.5f);
  if(!(g_opt_upscaler==1 && !g_gles && (sw<dw || sh<dh) && fsr_draw(tex,xf,sw,sh,(ww-dw)/2,(wh-dh)/2,dw,dh))){
  if(g_down_prog){ glUniform4fv(g_down_xf,1,xf); float pxv[4]={ fabsf_(xf[2])/(float)(dw>0? dw : 1), fabsf_(xf[3])/(float)(dh>0? dh : 1), g_opt_aa? 1.0f : 0.0f, g_opt_sharp>0? (float)g_opt_sharp/100.0f : 0.0f }; glUniform4fv(g_down_px,1,pxv); }
  else { static GLint xl=-2; static GLuint xp; if(xl==-2 || xp!=g_blit_prog){ xl=glGetUniformLocation(g_blit_prog,"xf"); xp=g_blit_prog; } glUniform4fv(xl,1,xf); }
  glBindVertexArray(g_scratch_vao); glDrawArrays(GL_TRIANGLE_STRIP,0,4); }
  { /* test only: SWR_TEST_BACKBUFFER=frame,frame,...:prefix writes the window's back buffer (what goes on screen,
       after the window pass) as prefix<frame>.ppm. Desktop grabs need the game in front; this does not */
    static int cfg; static const char* list; static char pre[512]; extern int g_frames; static int last=-1;
    if(!cfg){ cfg=1; const char* e=getenv("SWR_TEST_BACKBUFFER"); const char* c=e? strchr(e,':') : NULL; if(c){ list=e; snprintf(pre,sizeof pre,"%s",c+1); } }
    if(list && g_frames!=last){ last=g_frames; const char* p=list;
      while(*p && *p!=':'){ int f=atoi(p); if(f==g_frames){ u8* px=malloc((size_t)ww*wh*3);
          if(px){ glReadBuffer(GL_BACK); glPixelStorei(GL_PACK_ALIGNMENT,1); glReadPixels(0,0,ww,wh,GL_RGB,GL_UNSIGNED_BYTE,px);
            char fn[600]; snprintf(fn,sizeof fn,"%s%d.ppm",pre,f); FILE* o=fopen(fn,"wb");
            if(o){ fprintf(o,"P6\n%d %d\n255\n",ww,wh); for(int y=wh-1;y>=0;y--) fwrite(px+(size_t)y*ww*3,1,(size_t)ww*3,o); fclose(o); } free(px); } }
        while(*p && *p!=',' && *p!=':') p++; if(*p==',') p++; } } }
  rec_capture(tex,xf,tw,th); shot8_capture(tex,xf,tw,th); glUseProgram(g_blit_prog); glBindFramebuffer(GL_FRAMEBUFFER,0); glBindTexture(GL_TEXTURE_2D,tex);
  glTexParameteri(GL_TEXTURE_2D,0x8A48,0x8A49); }   /* restore DECODE for when the game samples it */
static void screen_swap(void){ TM(TM_SWAP,backend_gl_swap()); state_dirty(); g_pipe_on=0; mb_reset(); }   /* Android overlay may touch state/program */

/* ============================================================ LSFG frame gen (user's own Lossless.dll) */
extern int lsfg_init(void); extern int lsfg_ready(void); extern int lsfg_context(u32,u32); extern GLuint lsfg_in_tex(void); extern void lsfg_reset(void); extern int lsfg_process(int, GLuint*);
extern int g_lsfg_mult, g_lsfg_height; extern float g_lsfg_target;
static GLuint g_lf_fbo; static u64 g_lf_last, g_lf_int=33333333ull; static int g_lf_on, g_lf_W, g_lf_H;
typedef struct { GLuint tex; u64 t; } LfQ; static LfQ g_lfq[6]; static int g_lfn; static u64 st_lsfg_gen, st_lsfg_ns;
static const float XF_ID[4]={0,0,1,1};

static void lf_flush(void){ for(int i=0;i<g_lfn;i++){ screen_quad(g_lfq[i].tex,XF_ID,g_lf_W,g_lf_H); screen_swap(); } g_lfn=0; }

static void lsfg_pump(void){ if(!g_lfn) return; u64 now=plat_ns(); int k=0;
  while(k<g_lfn && now>=g_lfq[k].t){ screen_quad(g_lfq[k].tex,XF_ID,g_lf_W,g_lf_H); screen_swap(); k++; }
  if(k){ memmove(g_lfq,g_lfq+k,(size_t)(g_lfn-k)*sizeof *g_lfq); g_lfn-=k; } }

/* real frame: copy into the LSFG input, generate the in-between frames and present them spread over the
   interval, real one last. 0 = not active (already at target, or no dll) */
static int g_blit_rt;   /* shown image is an RT, i.e. scaled by the res scale */
static int lsfg_frame(GLuint tex, const float* xf, int tw, int th){
  if(!lsfg_ready() || tw<=0 || th<=0) return 0;
#ifdef _WIN32
  { extern volatile int g_vt_on; if(g_vt_on){ lf_flush(); g_lf_on=0; return 0; } }   /* smooth recording: only real frames */
#endif
  u64 now=plat_ns();
  if(g_lf_last){ u64 d=now-g_lf_last; if(d>250000000ull) d=250000000ull; g_lf_int=(g_lf_int*7+d)/8; }
  g_lf_last=now;
  double base=1e9/(double)g_lf_int;
  int m=(int)(g_lsfg_target/base+0.5); if(m>g_lsfg_mult) m=g_lsfg_mult;
  if(base>g_lsfg_target*(g_lf_on? 0.92 : 0.85)) m=1;     /* already at target */
  { static int ls=-1; int st= m>=2? m : 0; if(st!=ls){ ls=st;
#ifdef _WIN32
      extern void backend_lsfg_state(int,int); backend_lsfg_state(st!=0,st);
#endif
      LOG("lsfg: %s\n",st? "ON" : "standby (the game already reaches the target)"); } }
  if(m<2){ lf_flush(); g_lf_on=0; return 0; }
  /* at a low res scale the real image is smaller than the window; generating bigger just burns GPU on
     stretched pixels (x0.25 at 720p cost ~29ms on an iGPU). min 360 */
  int content= g_blit_rt? (int)(th*g_scale+0.5f) : th; if(content<360) content=360; if(content>th) content=th;
  u32 H=(u32)(content<g_lsfg_height? content : g_lsfg_height), W=(u32)((u64)H*(u32)tw/(u32)th)&~1u; if(W<16 || H<16) return 0;
  if(!lsfg_context(W,H)){ return 0; }
  if(!g_lf_on){ g_lf_on=1; lsfg_reset(); }
  lf_flush();
  g_lf_W=(int)W; g_lf_H=(int)H;
  GLuint in=lsfg_in_tex();
  if(!g_lf_fbo) glGenFramebuffers(1,&g_lf_fbo);
  glBindFramebuffer(GL_FRAMEBUFFER,g_lf_fbo); glFramebufferTexture2D(GL_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,in,0); { GLenum b=GL_COLOR_ATTACHMENT0; glDrawBuffers(1,&b); }
  glDisable(GL_SCISSOR_TEST); glDisable(GL_BLEND); glDisable(GL_DEPTH_TEST); glDisable(GL_CULL_FACE); glDisable(GL_STENCIL_TEST); glDisable(GL_FRAMEBUFFER_SRGB); glColorMaski(0,1,1,1,1);
  glViewport(0,0,(GLsizei)W,(GLsizei)H);
  glUseProgram(g_blit_prog); glActiveTexture(GL_TEXTURE0); glBindTexture(GL_TEXTURE_2D,tex); glBindSampler(0,0);
  glTexParameteri(GL_TEXTURE_2D,0x8A48,0x8A4A); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MIN_FILTER,GL_LINEAR); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MAG_FILTER,GL_LINEAR);
  { static const GLint idm[4]={GL_RED,GL_GREEN,GL_BLUE,GL_ALPHA}; glTexParameteriv(GL_TEXTURE_2D,GL_TEXTURE_SWIZZLE_RGBA,idm); }
  { static GLint xl=-2; static GLuint xp; if(xl==-2 || xp!=g_blit_prog){ xl=glGetUniformLocation(g_blit_prog,"xf"); xp=g_blit_prog; } glUniform4fv(xl,1,xf); }
  glBindVertexArray(g_scratch_vao); glDrawArrays(GL_TRIANGLE_STRIP,0,4);
  glTexParameteri(GL_TEXTURE_2D,0x8A48,0x8A49);
  GLuint outs[4]; u64 t0=plat_ns(); int n=lsfg_process(m-1,outs); st_lsfg_ns+=plat_ns()-t0;
  { static int nl; if(nl<4 && n>0){ nl++; glFinish(); LOG("lsfg: frame generated in %.1f ms (GPU included, x%d, base %.1f FPS)\n",(plat_ns()-t0)/1e6,m,base); } }
  { static int shot=-1, cnt; if(shot<0){ const char* e=getenv("SWR_LSFG_SHOT"); shot= e? atoi(e) : 0; }
    if(shot>0 && n>0 && ++cnt==shot){ extern void lsfg_debug_tex(GLuint*,GLuint*,u32*,u32*); GLuint a,b; u32 w,h; lsfg_debug_tex(&a,&b,&w,&h);
      GLuint tx[3]={a,outs[0],b}; u8* px=malloc((size_t)w*h*4*3); u8* row=malloc((size_t)w*3*3);
      for(int k=0;k<3;k++){ glBindTexture(GL_TEXTURE_2D,tx[k]); glPixelStorei(GL_PACK_ALIGNMENT,1); glGetTexImage(GL_TEXTURE_2D,0,GL_RGBA,GL_UNSIGNED_BYTE,px+(size_t)k*w*h*4); }
      FILE* f=fopen("lsfg_shot.ppm","wb"); if(f){ fprintf(f,"P6\n%u %u\n255\n",w*3,h);
        for(int y=(int)h-1;y>=0;y--){ for(int k=0;k<3;k++) for(u32 x=0;x<w;x++){ u8* q=px+(size_t)k*w*h*4+((size_t)y*w+x)*4; memcpy(row+((size_t)k*w+x)*3,q,3); } fwrite(row,1,(size_t)w*9,f); }
        fclose(f); LOG("lsfg: previous | generated | current saved to lsfg_shot.ppm\n"); }
      free(px); free(row); mb_reset(); } }
  /* the LSFG dispatches clobbered programs, textures, samplers and UBO 0 */
  g_pipe_on=0; state_dirty(); mb_reset(); memset(g_ub_bound,0,sizeof g_ub_bound); glBindFramebuffer(GL_FRAMEBUFFER,g_fbo);
  g_last_present_tex=in; g_last_flip=0; g_last_w=(int)W; g_last_h=(int)H; g_last_is_rt=0;
  if(n<=0){ screen_quad(in,XF_ID,(int)W,(int)H); screen_swap(); return 1; }
  u64 step=g_lf_int/(u64)(n+1);
  screen_quad(outs[0],XF_ID,(int)W,(int)H); screen_swap(); st_lsfg_gen+=(u64)n;
  for(int k=1;k<n;k++){ g_lfq[g_lfn].tex=outs[k]; g_lfq[g_lfn].t=now+step*(u64)k; g_lfn++; }
  g_lfq[g_lfn].tex=in; g_lfq[g_lfn].t=now+step*(u64)n; g_lfn++;
  return 1; }

/* Diagnostic only: sample the actual final image before presentation and
   preserve render targets at abrupt brightness drops, without timing F5. */
static void dump_rts(void);
/* Only active under RenderDoc injection and the diagnostic launcher.
   Queue a short run of full frames after the first measured brightness drop. */
static void renderdoc_capture_drop(void){
#ifdef _WIN32
  static int queued;
  if(queued || !getenv("SWR_CAPTURE_RENDERDOC"))return;
  HMODULE module=GetModuleHandleA("renderdoc.dll");
  pRENDERDOC_GetAPI get_api=module?(pRENDERDOC_GetAPI)GetProcAddress(module,"RENDERDOC_GetAPI"):NULL;
  RENDERDOC_API_1_6_0* api=NULL;
  if(!get_api || !get_api(eRENDERDOC_API_Version_1_6_0,(void**)&api)){
    queued=1;LOG("RenderDoc: capture API unavailable\n");return;
  }
  queued=1;
  api->TriggerMultiFrameCapture(4);
  LOG("RenderDoc: queued four full frames after brightness drop at frame %u\n",g_frame);
#endif
}
static void lighting_auto_capture(GLuint tex,int tw,int th){
  static int enabled=-1; if(enabled<0) enabled=getenv("SWR_CAPTURE_LIGHTING")!=NULL;
  if(!enabled || g_frame<1200 || tw<16 || th<16) return;
  static GLuint sf,df,small; static u8 previous[16*9*4]; static float last;
  static float raw_previous[5][16*9*4];
  static int have,captures; if(captures>=3)return;
  if(!small){ glGenTextures(1,&small); glBindTexture(GL_TEXTURE_2D,small); glTexStorage2D(GL_TEXTURE_2D,1,GL_RGBA8,16,9); glGenFramebuffers(1,&sf);glGenFramebuffers(1,&df); }
  glBindFramebuffer(GL_READ_FRAMEBUFFER,sf);glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,tex,0);glReadBuffer(GL_COLOR_ATTACHMENT0);
  glBindFramebuffer(GL_DRAW_FRAMEBUFFER,df);glFramebufferTexture2D(GL_DRAW_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,small,0);{GLenum b=GL_COLOR_ATTACHMENT0;glDrawBuffers(1,&b);}
  glDisable(GL_SCISSOR_TEST);glDisable(GL_FRAMEBUFFER_SRGB);glColorMaski(0,1,1,1,1);
  glBlitFramebuffer(0,0,SC(tw),SC(th),0,0,16,9,GL_COLOR_BUFFER_BIT,GL_LINEAR);
  glBindFramebuffer(GL_READ_FRAMEBUFFER,df);glReadBuffer(GL_COLOR_ATTACHMENT0);u8 pixels[16*9*4];glReadPixels(0,0,16,9,GL_RGBA,GL_UNSIGNED_BYTE,pixels);
  float mean=0;for(int y=1;y<8;y++)for(int x=1;x<15;x++){u8*p=pixels+(y*16+x)*4;mean+=(p[0]+p[1]+p[2])/3.0f;}mean/=98;
  /* Preserve linear floating-point inputs, not 8-bit thumbnails: HDR values
     and non-finite values disappear when converted to screenshot bytes. */
  static GLuint fsmall; if(!fsmall){glGenTextures(1,&fsmall);glBindTexture(GL_TEXTURE_2D,fsmall);glTexStorage2D(GL_TEXTURE_2D,1,GL_RGBA32F,16,9);}
  static const u64 addresses[5]={0x5c0550000ull,0x5bf890000ull,0x5bfef0000ull,0x5c1210000ull,0x5c1ed0000ull};
  float raw[5][16*9*4];memset(raw,0,sizeof raw);
  for(int k=0;k<5;k++){
    Tex*q=tex_find_rt(addresses[k]);if(!q)continue;
    glBindFramebuffer(GL_READ_FRAMEBUFFER,sf);glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,q->id,0);glReadBuffer(GL_COLOR_ATTACHMENT0);
    glBindFramebuffer(GL_DRAW_FRAMEBUFFER,df);glFramebufferTexture2D(GL_DRAW_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,fsmall,0);{GLenum b=GL_COLOR_ATTACHMENT0;glDrawBuffers(1,&b);}
    glBlitFramebuffer(0,0,SC(q->w),SC(q->h),0,0,16,9,GL_COLOR_BUFFER_BIT,GL_NEAREST);
    glBindFramebuffer(GL_READ_FRAMEBUFFER,df);glReadBuffer(GL_COLOR_ATTACHMENT0);glReadPixels(0,0,16,9,GL_RGBA,GL_FLOAT,raw[k]);
  }
  glBindFramebuffer(GL_FRAMEBUFFER,g_fbo);state_dirty();mb_reset();
  if(have && last>10 && mean<last*0.78f){
    renderdoc_capture_drop();
    captures++;plat_mkdir("captures");char path[256];snprintf(path,sizeof path,"captures/lighting-drop-%d.txt",captures);FILE*f=fopen(path,"w");
    if(f){fprintf(f,"frame=%u previous_mean=%.3f current_mean=%.3f\n",g_frame,last,mean);fclose(f);}
    for(int side=0;side<2;side++){snprintf(path,sizeof path,"captures/lighting-drop-%d-%s.ppm",captures,side?"dark":"before");f=fopen(path,"wb");if(f){fprintf(f,"P6\n16 9\n255\n");u8*p=side?pixels:previous;for(int y=8;y>=0;y--)for(int x=0;x<16;x++)fwrite(p+(y*16+x)*4,1,3,f);fclose(f);}}
    for(int side=0;side<2;side++){
      snprintf(path,sizeof path,"captures/lighting-drop-%d-%s.f32",captures,side?"dark":"before");f=fopen(path,"wb");if(f){fwrite(side?raw:raw_previous,1,sizeof raw,f);fclose(f);}
      snprintf(path,sizeof path,"captures/lighting-drop-%d-%s-constants.bin",captures,side?"dark":"before");f=fopen(path,"wb");if(f){u32 n=side?lp_count:lp_prev_count;fwrite(&n,4,1,f);fwrite(side?lp_current:lp_previous,sizeof(LightingPayload),n,f);fclose(f);}
    }
    LOG("lighting capture: drop %d, frame %u, brightness %.2f -> %.2f; dumping current render targets\n",captures,g_frame,last,mean);dump_rts();
  }
  memcpy(raw_previous,raw,sizeof raw);lp_prev_count=lp_count;memcpy(lp_previous,lp_current,lp_count*sizeof(LightingPayload));
  memcpy(previous,pixels,sizeof pixels);last=mean;have=1;
}
static void blit_to_screen(GLuint tex, int flip, int tw, int th){ state_dirty();
  lighting_auto_capture(tex,tw,th);
  /* game-requested crop (e.g. 1280x720 inside a 1920x1080 buffer) */
  float u0=0, v0=0, u1=1, v1=1; { i32 l=g_vi_crop[0], t=g_vi_crop[1], r=g_vi_crop[2], b=g_vi_crop[3];
    if(r>l && b>t && tw>0 && th>0 && r<=tw*4 && b<=th*4){ u0=(float)l/tw; u1=(float)r/tw; v0=(float)t/th; v1=(float)b/th; tw=r-l; th=b-t; } }
  if(g_vi_transform&2){ float x=v0; v0=v1; v1=x; }   /* FLIP_V */
  if(g_vi_transform&1){ float x=u0; u0=u1; u1=x; }   /* FLIP_H */
  float xf[4]; if(flip){ xf[0]=u0; xf[1]=v1; xf[2]=u1-u0; xf[3]=v0-v1; } else { xf[0]=u0; xf[1]=1-v1; xf[2]=u1-u0; xf[3]=v1-v0; }
  if(lsfg_frame(tex,xf,tw,th)) return;
  screen_quad(tex,xf,tw,th); screen_swap();
  g_last_present_tex=tex; g_last_flip=flip; g_last_w=tw; g_last_h=th;
}

static void present_cpu(u32* px, int w, int h){
  if(!g_cpu_tex || g_cpu_w!=w || g_cpu_h!=h){ if(g_cpu_tex){ glDeleteTextures(1,&g_cpu_tex); g_fb_sig_ok=0; } glGenTextures(1,&g_cpu_tex); glBindTexture(GL_TEXTURE_2D,g_cpu_tex); glTexStorage2D(GL_TEXTURE_2D,1,GL_RGBA8,w,h); g_cpu_w=w; g_cpu_h=h; }
  glBindTexture(GL_TEXTURE_2D,g_cpu_tex); glPixelStorei(GL_UNPACK_ROW_LENGTH,0); glTexSubImage2D(GL_TEXTURE_2D,0,0,0,w,h,GL_RGBA,GL_UNSIGNED_BYTE,px);
  blit_to_screen(g_cpu_tex,1,w,h); g_last_is_rt=0; }
/* eviction: free memory-backed textures unused for ~40s and orphaned RTs, otherwise switching worlds slowly
   eats the iGPU's shared RAM. walks part of the table each frame; textures get recreated from memory if needed */
static u64 st_tex_evict, st_vb_evict;

static void tex_free(Tex* t){
  aj_forget(t); free(t->slh);
  glDeleteTextures(1,&t->id); if(t->view) glDeleteTextures(1,&t->view); if(t->pre) glDeleteTextures(1,&t->pre);
  if(t->crop){ glDeleteTextures(1,&t->crop->id); if(t->crop->view) glDeleteTextures(1,&t->crop->view); free(t->crop); }
  if(t->vol){ glDeleteTextures(1,&t->vol->id); if(t->vol->view) glDeleteTextures(1,&t->vol->view); free(t->vol); }
  if(t->lay){ glDeleteTextures(1,&t->lay->id); if(t->lay->view) glDeleteTextures(1,&t->lay->view); free(t->lay); }
  free(t); }

static void gpu_evict_step(void){
  static u32 cur, vcur; if(g_tr_on) return; int any=0;
  for(int n=0;n<TEXH/64;n++,cur=(cur+1)&(TEXH-1)){
    for(Tex** pp=&texh[cur];*pp;){ Tex* t=*pp; u32 age=g_frame-t->last_used; int busy=(t==g_zt); for(int i=0;i<8;i++) if(g_rt[i]==t) busy=1;
      int old= t->is_rt? (t->gva==~0ull && age>300) : (age>2400);
      if(old && !busy){ *pp=t->next; tex_free(t); st_tex_evict++; any=1; } else pp=&t->next; } }
  if(any){ mb_reset(); g_fb_sig_ok=0; memset(g_tdc,0,sizeof g_tdc); g_tmap_gen++; }
  int vany=0;
  for(int n=0;n<2048/64;n++,vcur=(vcur+1)&2047){
    for(VbC** pp=&vbc[vcur];*pp;){ VbC* e=*pp;
      if(g_submit_epoch-e->epoch>4800){ *pp=e->next; glDeleteBuffers(1,&e->id); free(e); st_vb_evict++; vany=1; } else pp=&e->next; } }
  if(vany) g_va_inval=1; }

static int present_addr(u64 cpu_addr, int w, int h){
  /* find the RT whose gva maps this memory */
  Tex* best=NULL;
  for(int k=0;k<TEXH;k++) for(Tex* t=texh[k];t;t=t->next) if(t->is_rt && gmmu_translate(t->gva)==cpu_addr){ if(!best || (t->w==(u32)w && t->h==(u32)h) || t->last_used>best->last_used) best=t; }
  trace_note("PRESENT %llx %dx%d -> %s %llx\n",(unsigned long long)cpu_addr,w,h,best?"rt":"(none, CPU)",(unsigned long long)(best?best->gva:0));
  { /* A frame that had draws skipped because their shaders were still building is not shown: the last whole picture
       stays up (at most 30 frames in a row) while the game runs on. Shown, it had objects drawn without their material
       (flat cream shapes) and old pixels where draws were missing (ghost images piling up). The game keeps its
       pace, so the picture and the sound stay together. SWR_NO_FRAME_HOLD=1: show them as before */
    static int on=-1; static u64 mark; static int held; static u64 st_held, st_shown; if(on<0) on=!getenv("SWR_NO_FRAME_HOLD");
    u64 sk=st_compiling-mark; mark=st_compiling;
    if(on && best && sk && held<30 && g_last_present_tex){ held++; st_held++;
      static u64 lt; u64 now=plat_ns(); if(now-lt>10000000000ull){ lt=now; LOG("shaders: %llu frames with draws still building were held back (the last whole picture stayed up)\n",(unsigned long long)st_held); }
      best->last_used=g_frame; return 1; }
    held=0; st_shown++; }
  if(best){ best->last_used=g_frame; g_blit_rt=1; blit_to_screen(best->id,1,(int)best->w,(int)best->h); g_blit_rt=0; g_last_is_rt=1; st_pres_rt++; return 1; }
  st_pres_cpu++;
  static int said; if(said<3){ said++;
    LOG("gpu: the image to present (%llx %dx%d) is not a known render target. Render targets:\n",(unsigned long long)cpu_addr,w,h);
    int n=0; for(int k=0;k<TEXH && n<12;k++) for(Tex* t=texh[k];t && n<12;t=t->next) if(t->is_rt){ n++;
      LOG("   rt gva=%llx cpu=%llx %ux%u fmt=%x used=%u\n",(unsigned long long)t->gva,(unsigned long long)gmmu_translate(t->gva),t->w,t->h,t->fkey,t->last_used); }
    if(!n) LOG("   (none: the game has not drawn with the GPU yet)\n"); }
  return 0; }

/* ============================================================ GPU thread */
extern void gpu_submit_now(u64* e, u32 n, u32 channel);
static u64 g_last_shot_hash; static u32 g_shot_done;   /* sequence number of the last screenshot taken */
static void do_screenshot(const char* path){
  int w=g_last_w? g_last_w : 1280, h=g_last_h? g_last_h : 720; if(g_last_is_rt){ w=(int)SC((u32)w); h=(int)SC((u32)h); }
  u8* px=malloc((size_t)w*h*4);
  if(g_last_present_tex){ GLuint fb; glGenFramebuffers(1,&fb); glBindFramebuffer(GL_FRAMEBUFFER,fb);
    glFramebufferTexture2D(GL_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,g_last_present_tex,0); glReadBuffer(GL_COLOR_ATTACHMENT0);
    glPixelStorei(GL_PACK_ALIGNMENT,1); glReadPixels(0,0,w,h,GL_RGBA,GL_UNSIGNED_BYTE,px); glBindFramebuffer(GL_FRAMEBUFFER,0); glDeleteFramebuffers(1,&fb); }
  else memset(px,0,(size_t)w*h*4);
  u64 hh=1469598103934665603ull;
  for(int y=0;y<h;y++){ int sy= g_last_flip? h-1-y : y; for(int x=0;x<w;x++){ u32 v; memcpy(&v,px+((size_t)sy*w+x)*4,4); v|=0xFF000000u; hh^=v; hh*=1099511628211ull; } }
  if(path){ char p[300]; snprintf(p,sizeof p,"%s.ppm",path); FILE* f=fopen(p,"wb");
    if(f){ fprintf(f,"P6\n%d %d\n255\n",w,h); for(int y=0;y<h;y++){ int sy= g_last_flip? h-1-y : y; for(int x=0;x<w;x++) fwrite(px+((size_t)sy*w+x)*4,1,3,f); } fclose(f); } }
  free(px); g_last_shot_hash=hh; }

/* debug: dump the recently used RTs to screenshots/ with some stats */
static void dump_rts(void){
  Tex* list[16]; int n=0;
  for(int k=0;k<TEXH;k++) for(Tex* t=texh[k];t;t=t->next) if(t->is_rt && !t->f.depth && !t->f.is_int){
    if(n<16){ list[n++]=t; } else { int mi=0; for(int i=1;i<16;i++) if(list[i]->last_used<list[mi]->last_used) mi=i; if(t->last_used>list[mi]->last_used) list[mi]=t; } }
  static int ndump; ndump++;
  LOG("---- render targets (dump %d, frame %u) ----\n",ndump,g_frame);
  plat_mkdir("captures");
  GLuint fb; glGenFramebuffers(1,&fb); glBindFramebuffer(GL_READ_FRAMEBUFFER,fb);
  for(int i=0;i<n;i++){ Tex* t=list[i]; u32 w=SC(t->w), h=SC(t->h); if(!w||!h||w>8192||h>8192) continue;
    glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,t->id,0);
    if(glCheckFramebufferStatus(GL_READ_FRAMEBUFFER)!=GL_FRAMEBUFFER_COMPLETE){ LOG("  rt %llx %ux%u fmt=%x: cannot be read\n",(unsigned long long)t->gva,t->w,t->h,t->fkey); continue; }
    u8* px=malloc((size_t)w*h*4); glReadBuffer(GL_COLOR_ATTACHMENT0); glPixelStorei(GL_PACK_ALIGNMENT,1); glReadPixels(0,0,(GLsizei)w,(GLsizei)h,GL_RGBA,GL_UNSIGNED_BYTE,px);
    u64 sr=0,sg=0,sb=0,sa=0,nz=0; size_t np=(size_t)w*h;
    for(size_t k=0;k<np;k++){ u8* q=px+k*4; sr+=q[0]; sg+=q[1]; sb+=q[2]; sa+=q[3]; if(q[0]+q[1]+q[2]>12) nz++; }
    LOG("  rt %llx %ux%u fmt=%x used=%u  average color=(%llu,%llu,%llu,a%llu)  non-black=%llu%%\n",(unsigned long long)t->gva,t->w,t->h,t->fkey,t->last_used,
      (unsigned long long)(sr/np),(unsigned long long)(sg/np),(unsigned long long)(sb/np),(unsigned long long)(sa/np),(unsigned long long)(nz*100/np));
    /* downscaled, max 480 wide */
    u32 step=(w+479)/480; if(!step) step=1; u32 ow=w/step, oh=h/step; char path[256]; snprintf(path,sizeof path,"captures/rt_%d_%02d_%llx_%ux%u.ppm",ndump,i,(unsigned long long)t->gva,t->w,t->h);
    FILE* f=fopen(path,"wb"); if(f){ fprintf(f,"P6\n%u %u\n255\n",ow,oh); for(u32 y=0;y<oh;y++) for(u32 x=0;x<ow;x++){ u8* q=px+(((size_t)(h-1-y*step))*w+x*step)*4; fwrite(q,1,3,f); } fclose(f); }
    free(px); }
  glBindFramebuffer(GL_READ_FRAMEBUFFER,0); glDeleteFramebuffers(1,&fb);
  LOG("--------------------------------------------\n"); fflush(NULL);
}

static void APIENTRY gl_dbg(GLenum src, GLenum type, GLuint id, GLenum sev, GLsizei len, const GLchar* msg, const void* up){
  (void)src;(void)id;(void)len;(void)up; if(sev==GL_DEBUG_SEVERITY_NOTIFICATION) return; if(type==GL_DEBUG_TYPE_ERROR) WARN("GL: %s\n",msg); }
/* ============================================================ shader pack
   every new program's GLSL (driver independent) gets appended to shader_cache/shader_pack.bin. at startup
   whatever isn't in the binary cache yet is compiled in the background. the pack can be moved to another PC */
#define PACK_PATH "shader_cache/shader_pack_v3.bin"   /* versioned with the translator */
static u64* pk_keys; static u32 pk_n, pk_cap;

static int pk_has(u64 k){ if(!pk_cap) return 0; u32 i=(u32)(k^(k>>29))&(pk_cap-1); while(pk_keys[i]){ if(pk_keys[i]==k) return 1; i=(i+1)&(pk_cap-1); } return 0; }

static void pk_put(u64 k){ if(!k) k=1; if(pk_n*2>=pk_cap){ u32 oc=pk_cap; u64* ok=pk_keys; pk_cap= oc? oc*2 : 4096; pk_keys=calloc(pk_cap,8); pk_n=0; for(u32 i=0;i<oc;i++) if(ok[i]) pk_put(ok[i]); free(ok); }
  u32 i=(u32)(k^(k>>29))&(pk_cap-1); while(pk_keys[i]){ if(pk_keys[i]==k) return; i=(i+1)&(pk_cap-1); } pk_keys[i]=k; pk_n++; }
/* disk writes happen on a background thread; with AV scanning, an fopen on Windows can take tens of ms */
typedef struct AwJob { struct AwJob* next; char path[200]; u8* data; size_t n; int append; } AwJob;
static AwJob* volatile g_aw_head; static AwJob* g_aw_tail; static PMutex g_aw_m; static volatile int g_aw_on;

static void aw_thread(void* arg){ plat_diag_role("cache-writer"); (void)arg; plat_thread_low_priority();
  for(;;){ pm_lock(&g_aw_m); AwJob* j=g_aw_head; if(j){ g_aw_head=j->next; if(!g_aw_head) g_aw_tail=NULL; } pm_unlock(&g_aw_m);
    if(!j){ plat_sleep_ns(20000000); continue; }
    FILE* f=fopen(j->path,j->append? "ab" : "wb"); if(f){ fwrite(j->data,1,j->n,f); fclose(f); } free(j->data); free(j); } }

/* "A record is never left out for that" (Eden shader_cache_v2 cache_writer), at exit: whatever the
   writer thread still holds is written synchronously here, with a 3 s deadline so quit can't hang.
   Jobs are taken under the same lock, so nothing is written twice. Build 23 POC. */
static void aw_drain_exit(void){ u64 dl=plat_ns()+3000000000ull;
  for(;;){ pm_lock(&g_aw_m); AwJob* j=g_aw_head; if(j){ g_aw_head=j->next; if(!g_aw_head) g_aw_tail=NULL; } pm_unlock(&g_aw_m);
    if(!j){ if(plat_ns()>dl) break; plat_sleep_ns(1000000); continue; }
    FILE* f=fopen(j->path,j->append? "ab" : "wb"); if(f){ fwrite(j->data,1,j->n,f); fclose(f); } free(j->data); free(j);
    if(plat_ns()>dl) break; } }
static void aw_write(const char* path, const void* d, size_t n, int append){
  if(!g_aw_on){ pm_init(&g_aw_m); g_aw_on= plat_thread(aw_thread,NULL,256*1024)? -1 : 1; if(g_aw_on==1) atexit(aw_drain_exit); }
  if(g_aw_on<0){ FILE* f=fopen(path,append? "ab" : "wb"); if(f){ fwrite(d,1,n,f); fclose(f); } return; }
  AwJob* j=calloc(1,sizeof *j); snprintf(j->path,sizeof j->path,"%s",path); j->data=malloc(n?n:1); memcpy(j->data,d,n); j->n=n; j->append=append;
  pm_lock(&g_aw_m); if(g_aw_tail) g_aw_tail->next=j; else g_aw_head=j; g_aw_tail=j; pm_unlock(&g_aw_m); }

static void pack_add(u64 key, Sh* vs, Sh* fs){
  if(!vs->src || !fs->src || pk_has(key)) return; pk_put(key);
  u32 a=(u32)strlen(vs->src), b=(u32)strlen(fs->src), mg=0x4B435053; size_t n=4+8+4+a+4+b; u8* d=malloc(n), *q=d;
  memcpy(q,&mg,4); q+=4; memcpy(q,&key,8); q+=8; memcpy(q,&a,4); q+=4; memcpy(q,vs->src,a); q+=a; memcpy(q,&b,4); q+=4; memcpy(q,fs->src,b);
  aw_write(PACK_PATH,d,n,1); free(d); }

static void pack_add_sh(u64 key, Sh* s){
  if(!s->src || pk_has(key)) return; pk_put(key);
  u32 a=(u32)strlen(s->src), mg=0x33504853, st=(u32)s->stage; u8* d=malloc(20+a); { u8* q=d; memcpy(q,&mg,4); q+=4; memcpy(q,&key,8); q+=8; memcpy(q,&st,4); q+=4; memcpy(q,&a,4); q+=4; memcpy(q,s->src,a); }
  aw_write(PACK_PATH,d,20+a,1); free(d); }
typedef struct { u64 key; char* vs; char* fs; int sep; u32 stage; } PackEnt;
static PackEnt* wq; static u32 wq_n, wq_i, wq_done;
typedef struct { GLuint p, a, b; u64 key; } WarmJob;
static WarmJob wj[6]; static int wj_n;

static void warm_load(void){
  pcache_init();translated_load(); FILE* f=fopen(PACK_PATH,"rb"); if(!f) return; u32 cap=0;
  for(;;){ u32 mg,a,b; u64 key; if(fread(&mg,4,1,f)!=1 || (mg!=0x4B435053 && mg!=0x33504853) || fread(&key,8,1,f)!=1) break;
    if(mg==0x33504853){ u32 st=0; if(fread(&st,4,1,f)!=1 || fread(&a,4,1,f)!=1 || a>(8u<<20)) break;
      char* src=malloc(a+1); if(fread(src,1,a,f)!=a){ free(src); break; } src[a]=0;
      /* a stale translation (shader.h) is not queued and its key stays free, so the pack takes the new one */
      if(pk_has(key) || shader_glsl_stale(src)){free(src);continue;}pk_put(key);
      if(g_worker!=1){
        if(g_pcache>0 && (st!=ST_VS || strstr(src,"gl_Position = vec4(0.0, 0.0, 0.0, 1.0)"))){
          char path[160];snprintf(path,sizeof path,"shader_cache/%s_s%016llx.bin",g_pc_tag,(unsigned long long)key);
          GLuint p=binary_load(path,1);if(p) warm_stage_put(key,p,ULOC_LAZY);
        }free(src);continue;
      }
      char path[160]; snprintf(path,sizeof path,"shader_cache/%s_s%016llx.bin",g_pc_tag,(unsigned long long)key);
      FILE* t= g_pcache? fopen(path,"rb") : NULL; if(t){ fclose(t); free(src); continue; }
      if(wq_n>=cap){ cap= cap? cap*2 : 256; wq=realloc(wq,cap*sizeof *wq); } wq[wq_n].key=key; wq[wq_n].vs=src; wq[wq_n].fs=NULL; wq[wq_n].sep=1; wq[wq_n].stage=st; wq_n++; continue; }
    if(fread(&a,4,1,f)!=1 || a>(8u<<20)) break;
    char* vs=malloc(a+1); if(fread(vs,1,a,f)!=a){ free(vs); break; } vs[a]=0;
    if(fread(&b,4,1,f)!=1 || b>(8u<<20)){ free(vs); break; } char* fs=malloc(b+1); if(fread(fs,1,b,f)!=b){ free(vs); free(fs); break; } fs[b]=0;
    if(pk_has(key) || shader_glsl_stale(vs) || shader_glsl_stale(fs)){ free(vs); free(fs); continue; } pk_put(key);
    char path[160]; snprintf(path,sizeof path,"shader_cache/%s_%016llx.bin",g_pc_tag,(unsigned long long)key);
    FILE* t= g_pcache? fopen(path,"rb") : NULL; if(t){ fclose(t); free(vs); free(fs); continue; }   /* already have a binary for this PC */
    if(wq_n>=cap){ cap= cap? cap*2 : 256; wq=realloc(wq,cap*sizeof *wq); } wq[wq_n].key=key; wq[wq_n].vs=vs; wq[wq_n].fs=fs; wq[wq_n].sep=0; wq[wq_n].stage=0; wq_n++; }
  fclose(f);
  if(warm_stage_count)LOG("shaders: %u cached stage programs prepared before starting the game\n",warm_stage_count);
  if(wq_n) LOG("shaders: %u from the pack are precompiled in the background while you play\n",wq_n); }
static WJob* wlo[16]; static int wlo_n;

static void warm_step(void){
  if(g_worker==1){   /* compile thread available: feed it a few low priority jobs at a time */
    for(int j=0;j<wlo_n;){ if(__atomic_load_n(&wlo[j]->state,__ATOMIC_ACQUIRE)){ free(wlo[j]->own_vs); free(wlo[j]->own_fs); free(wlo[j]); wlo[j]=wlo[--wlo_n]; wq_done++;
        if(wq_done==wq_n) LOG("shaders: precompiled pack (%u programs)\n",wq_n); } else j++; }
    while(wlo_n<(g_workers_up>2? 16 : 8) && wq_i<wq_n){ PackEnt* e=&wq[wq_i]; WJob* j=calloc(1,sizeof *j); j->own_vs=e->vs; j->own_fs=e->fs; j->vs=e->vs; j->fs=e->fs; j->key=e->key; j->keep=0; j->sep=e->sep; j->stype= e->stage==ST_VS? GL_VERTEX_SHADER : GL_FRAGMENT_SHADER;
      if(!wr_push(&wq_lo,j)){ free(j); break; } e->vs=e->fs=NULL; wq_i++; wlo[wlo_n++]=j; }
    return; }
  if(g_par<=0 || !g_pcache) return;
  for(int j=0;j<wj_n;){ GLint done=0; glGetProgramiv(wj[j].p,0x91B1,&done); if(!done){ j++; continue; }
    GLint ok=0; glGetProgramiv(wj[j].p,GL_LINK_STATUS,&ok);
    if(ok)binary_save(wj[j].p,wj[j].key,0);
    glDeleteProgram(wj[j].p); glDeleteShader(wj[j].a); glDeleteShader(wj[j].b); wj[j]=wj[--wj_n]; wq_done++;
    if(wq_done==wq_n) LOG("shaders: precompiled pack (%u programs)\n",wq_n); }
  while(wj_n<4 && wq_i<wq_n){ PackEnt* e=&wq[wq_i++]; if(e->sep){ free(e->vs); e->vs=NULL; wq_done++; continue; } WarmJob* j=&wj[wj_n++]; j->key=e->key;
    j->a=glCreateShader(GL_VERTEX_SHADER); const char* s1=e->vs; sh_source(j->a,s1); glCompileShader(j->a);
    j->b=glCreateShader(GL_FRAGMENT_SHADER); const char* s2=e->fs; sh_source(j->b,s2); glCompileShader(j->b);
    j->p=glCreateProgram(); glAttachShader(j->p,j->a); glAttachShader(j->p,j->b); p_glProgramParameteri(j->p,GL_PROGRAM_BINARY_RETRIEVABLE_HINT,GL_TRUE); glLinkProgram(j->p);
    free(e->vs); free(e->fs); e->vs=e->fs=NULL; } }
/* ============================================================ shader pre-build (ini prebuild_shaders=1)
   For a game that ships its shaders as NVN compiled programs in romfs/system/shd/*.bshdat (Metroid Prime 4 has no
   such folder: its shaders are found in GPU memory, see below). Before the game draws, every vertex and pixel program found there goes through what a draw does on first use (translate, sh_post, the
   separable program's binary under the same key), so a later draw loads a binary instead of compiling. Programs are
   keyed as a draw with all-float vertex attributes, textures and render targets keys them (key2 0): integer variants
   (skinning indices, integer targets) still build at first use. A file once done is listed (name and size) in
   shader_cache/prebuilt_<tag>.txt and skipped next time, so only new or changed files cost time */
int g_opt_prebuild=1;
extern int shader_program_check(const u8* code, u32 max_bytes, u32* out_len, int* type);
void (*g_backend_status)(const char* text);   /* the window title (backend_win32.c sets it); NULL elsewhere */
static void backend_status(const char* t){ if(g_backend_status) g_backend_status(t); }
static int pb_no_cb(u32 idx, u32 off, u32* out){ (void)idx; (void)off; *out=0; trans_overflow=1; return 0; }   /* no GPU state yet */
/* SWR_SHADER_SCAN=t1,t2,..: at those seconds, count the valid shader programs in GPU memory (every nvmap buffer),
   to see whether a game has its shaders in memory before it draws with them (diagnostic) */
extern u64 nvmap_addr(u32 h); extern u32 nvmap_size(u32 h);
static void shader_scan_diag(void){
  static int init, nat, next; static double at[8]; static u64 t0; static u64* seen;
  if(!init){ init=1; const char* e=getenv("SWR_SHADER_SCAN"); t0=plat_ns(); while(e && *e && nat<8){ at[nat++]=atof(e); e=strchr(e,','); if(e) e++; } }
  if(next>=nat || (double)(plat_ns()-t0)/1e9<at[next]) return;
  next++; if(!seen) seen=calloc(1u<<17,8); memset(seen,0,(1u<<17)*8);
  u64 s0=plat_ns(), bytes=0; u32 vs=0, fs=0, other=0, dup=0, bufs=0;
  for(u32 h=1;h<8192;h++){ u64 a=nvmap_addr(h); u32 n=nvmap_size(h); if(!a || n<128) continue;
    MemBlock b; mem_query(a,&b); if(!(b.perm&PERM_R) || a<b.addr || a-b.addr+n>b.size) continue;
    const u8* buf=GP(a); bytes+=n; bufs++;
    for(u64 o=0;o+128<=n;o+=4){ u32 w0; memcpy(&w0,buf+o,4); if(((w0>>5)&31)!=3 || ((w0&31)!=1 && (w0&31)!=2)) continue;
      u32 avail= n-o>0x10000? 0x10000 : (u32)(n-o), len=0; int ty=0; if(!shader_program_check(buf+o,avail,&len,&ty)) continue;
      u32 hl; u64 hh=shader_hash(buf+o,avail,&hl); u64 k=(hh^(u64)ty)|1; u32 i=(u32)(k^(k>>31))&0x1FFFF;
      while(seen[i] && seen[i]!=k) i=(i+1)&0x1FFFF;
      if(seen[i]){ dup++; continue; } seen[i]=k; if(ty==1) vs++; else if(ty==5) fs++; else other++; } }
  LOG("shader scan at %.0f s: %u vertex + %u pixel + %u other programs in %u buffers, %.0f MB of GPU memory (%u duplicates); %llu shaders used by draws so far; %.0f ms\n",
      at[next-1],vs,fs,other,bufs,bytes/1048576.0,dup,(unsigned long long)st_sh_new,(plat_ns()-s0)/1e6); }

static void prebuild_shaders(void){
  if(!g_opt_prebuild || g_gles || g_sep!=1) return;
  pcache_init(); if(g_pcache<=0){ LOG("shaders: pre-build needs program binaries, which this driver lacks\n"); return; }
  extern char g_romfs_dir_override[1024]; char dir[1200];
  if(g_romfs_dir_override[0]) snprintf(dir,sizeof dir,"%s/system/shd",g_romfs_dir_override); else snprintf(dir,sizeof dir,"%sromfs/system/shd",g_datadir);
  PDir d; if(plat_dir_open(&d,dir)){ LOG("shaders: pre-build: no shader folder at %s\n",dir); return; }
  typedef struct { char name[256]; u64 size; } PbFile; PbFile* fl=NULL; u32 nf=0, cap=0;
  while(plat_dir_next(&d)){ size_t l=strlen(d.name); if(d.is_dir || l<7 || l>=256 || strcmp(d.name+l-7,".bshdat")) continue;
    if(nf==cap){ cap= cap? cap*2 : 512; fl=realloc(fl,cap*sizeof *fl); } snprintf(fl[nf].name,256,"%s",d.name); fl[nf].size=d.size; nf++; }
  plat_dir_close(&d);
  char donep[200]; snprintf(donep,sizeof donep,"shader_cache/prebuilt_%s.txt",g_pc_tag);
  char* done=NULL; { FILE* f=fopen(donep,"rb"); if(f){ fseek(f,0,SEEK_END); long n=ftell(f); fseek(f,0,SEEK_SET); done=calloc(1,(size_t)n+2); done[0]='\n'; if(fread(done+1,1,(size_t)n,f)){} fclose(f); } }
  u32 todo=0; for(u32 i=0;i<nf;i++){ char ln[300]; snprintf(ln,sizeof ln,"\n%s %llu\n",fl[i].name,(unsigned long long)fl[i].size);
    if(done && strstr(done,ln)) fl[i].size=~0ull; else todo++; }   /* size ~0: already built */
  free(done);
  if(!todo){ LOG("shaders: pre-build: all %u shader files were built before\n",nf); free(fl); return; }
  LOG("shaders: pre-build: %u of %u shader files to go through\n",todo,nf);
  u64* seen=calloc(1u<<16,8); u32 nseen=0;   /* program hash ^ stage, open addressing */
  u64 t0=plat_ns(), last_ui=0; u32 progs=0, built=0, had=0, failed=0, filesdone=0; u64 compile_ns=0;
  FILE* df=fopen(donep,"ab");
  for(u32 fi=0;fi<nf;fi++){ if(fl[fi].size==~0ull) continue;
    char path[1500]; snprintf(path,sizeof path,"%s/%s",dir,fl[fi].name);
    FILE* f=fopen(path,"rb"); if(!f) continue; u8* buf=malloc(fl[fi].size+8); size_t n=fread(buf,1,fl[fi].size,f); fclose(f);
    for(size_t o=0;o+128<=n;o+=4){
      u32 w0; memcpy(&w0,buf+o,4); if(((w0>>5)&31)!=3 || ((w0&31)!=1 && (w0&31)!=2)) continue;
      u32 avail= n-o>0x10000? 0x10000 : (u32)(n-o), len=0; int ty=0;
      if(!shader_program_check(buf+o,avail,&len,&ty)) continue;
      int stage= ty==1? ST_VS : ty==5? ST_FS : -1; if(stage<0) continue;
      u32 hl; u64 h=shader_hash(buf+o,avail,&hl);
      { u64 k=(h^(u64)(stage+1))|1; u32 i=(u32)(k^(k>>31))&0xFFFF; while(seen[i] && seen[i]!=k) i=(i+1)&0xFFFF;
        if(seen[i]) continue; if(nseen>=60000) continue; seen[i]=k; nseen++; }
      progs++;
      ShaderInfo si; memset(&si,0,sizeof si); g_sh_bind= stage==ST_VS? 0 : 4;
      u64 tk=translated_key(h,stage,0,&si); Translated* c=translated_get(tk); char* src=NULL;
      if(c){ si=c->si; src=malloc(strlen(c->src)+1); strcpy(src,c->src); }
      else { trans_ndep=0; trans_overflow=0; g_shader_cb_read=pb_no_cb; src=shader_to_glsl(buf+o,avail,stage,&si); g_shader_cb_read=sh_cb_read;
        if(!src || si.unsupported){ free(src); failed++; continue; }
        src=sh_post(src,stage); if(stage==ST_FS) src=sh_nan_guard(src); translated_save(tk,&si,src); }   /* translated_save skips one that needed constant buffers */
      /* a BRX table needs the constant buffers, which a pre-build has not: every instruction would be a case, NVIDIA compiles
         that for minutes to fail, and the draw translates it again with the table anyway (another program) */
      if(strstr(src,SH_ALL_CASES)){ free(src); continue; }
      if(stage==ST_VS) src=dlg_vs_xfb(src);
      Sh* s=calloc(1,sizeof *s); s->stage=stage; s->hash=h; s->src=src; u64 key=sh_key(s);
      char bp[200]; snprintf(bp,sizeof bp,"shader_cache/%s_s%016llx.bin",g_pc_tag,(unsigned long long)key);
      FILE* t=fopen(bp,"rb");
      if(t){ fclose(t); had++; }
      else { u64 c0=plat_ns();
        GLuint a=glCreateShader(stage==ST_VS? GL_VERTEX_SHADER : GL_FRAGMENT_SHADER); const char* s1=src; sh_source(a,s1); glCompileShader(a);
        GLuint p=glCreateProgram(); glAttachShader(p,a); p_glProgramParameteri(p,0x8258,GL_TRUE); p_glProgramParameteri(p,GL_PROGRAM_BINARY_RETRIEVABLE_HINT,GL_TRUE);
        glLinkProgram(p); glDeleteShader(a); GLint ok=0; glGetProgramiv(p,GL_LINK_STATUS,&ok);
        if(ok){ binary_save(p,key,1); built++;
          /* kept ready for the game, as warm_load does with binaries from earlier runs (same stage rule): warm_load ran
             before this, so a program built now would otherwise be loaded back from disk at its first draw (measured
             10-20 ms each on a GTX 1080: 264 such loads in a first session) */
          if(stage!=ST_VS || strstr(src,"gl_Position = vec4(0.0, 0.0, 0.0, 1.0)")){ warm_stage_put(key,p,ULOC_LAZY); p=0; } }
        else failed++;
        if(p) glDeleteProgram(p); compile_ns+=plat_ns()-c0; }
      pack_add_sh(key,s); free(src); free(s);
      u64 now=plat_ns(); if(now-last_ui>250000000ull){ last_ui=now; char st[160];
        snprintf(st,sizeof st,"Building shaders: file %u of %u, %u shaders (%u new)",filesdone+1,todo,progs,built); backend_status(st); } }
    free(buf); filesdone++;
    if(df){ fprintf(df,"%s %llu\n",fl[fi].name,(unsigned long long)fl[fi].size); fflush(df); } }
  if(df) fclose(df);
  backend_status(NULL); free(seen); free(fl);
  LOG("shaders: pre-build: %u files, %u programs: %u compiled now (%.1f s), %u had a binary, %u failed; %.1f s in all\n",
      filesdone,progs,built,compile_ns/1e9,had,failed,(plat_ns()-t0)/1e9); }
/* ============================================================ shader pre-build from GPU memory
   ([Graphics] prebuild_shaders=1, the default). Metroid Prime 4 keeps its shaders compressed in MaterialArchive.arc (no
   NVN programs to find in the files, no romfs/system/shd), but unpacks them into GPU memory at boot: 662
   programs by 20 s into the intro, when draws had used 10. A scanner thread looks through every GPU buffer every few
   seconds and copies each new program; the GL thread translates a few per loop (time budget, so no hitch); the compile
   threads build them and the programs are kept ready (warm stages) and saved as binaries. So shaders are compiled
   before the game first draws with them, during the intro, and on later starts they all load from the cache.
   Translated as a draw with float attributes and targets would (key2 0), as prebuild_shaders does: an integer variant
   still compiles at its first use */
typedef struct { u8* code; u32 avail; int stage; u64 h, t; } MemProg;
static MemProg* g_mp; static u32 g_mp_n, g_mp_cap, g_mp_next; static PMutex g_mp_m; static int g_mp_on=-1;
static u32 g_mp_found, g_mp_built, g_mp_had, g_mp_failed, g_mp_logged; static u64 g_mp_ns;
typedef struct { WJob* j; u64 key; int stage; } MpJob;
static MpJob g_mpj[128]; static int g_mpj_n;   /* 63 + the variants of the last shader taken */
/* Which vertex attributes a vertex shader reads as integers (the draw learns it from the vertex format: shader_get
   attr_int), guessed from how its float translation first uses each register loaded from one: an index scaled by a stride
   (bitfieldExtract(r,0,16) * ...), shifted or added is an integer (bone and instance indices); uintBitsToFloat or
   float(bitfieldExtract(..)) is float data, packed 16-bit pairs included. Right for all 132 vertex shaders drawn in the
   first area (21 with integer attributes) */
static u32 vs_guess_int_attrs(const char* src){
  static signed char track[1024]; memset(track,-1,sizeof track); u32 voted=0, mask=0;
  const char* q=src? strstr(src,"void main") : NULL; if(!q) return 0;
  while(*q){ const char* e=strchr(q,'\n'); size_t len= e? (size_t)(e-q) : strlen(q), n= len<2047? len : 2047;
    char line[2048]; memcpy(line,q,n); line[n]=0; q+= e? len+1 : len;
    const char* l=line; while(*l==' ') l++; unsigned reg, at; char c;
    if(sscanf(l,"r%u = floatBitsToUint(in_attr%u.%c);",&reg,&at,&c)==3 && reg<1024 && at<32){ track[reg]=(signed char)at; continue; }
    u32 seen=0, isint=0;   /* this line's uses: an attribute is decided by the first line that uses one of its registers */
    for(const char* t=line;(t=strchr(t,'r'));t++){
      if(!isdigit((u8)t[1]) || (t>line && (isalnum((u8)t[-1])||t[-1]=='_'))) continue;
      char* end; unsigned long rg=strtoul(t+1,&end,10); if(isalnum((u8)*end)||*end=='_') continue;
      if(rg>=1024 || track[rg]<0) continue;
      u32 b=1u<<track[rg]; seen|=b;
      if(t-line>=16 && !strncmp(t-16,"bitfieldExtract(",16) && *end==','){ const char* k=end+1; while(isdigit((u8)*k)) k++; if(!strncmp(k,",16) *",6)) isint|=b; }
      if(!strncmp(end," <<",3) || (t-line>=2 && !strncmp(t-2,"+ ",2) && *end==')') || (t>line && t[-1]=='(' && !strncmp(end," +",2))) isint|=b; }
    seen&=~voted; voted|=seen; mask|=isint&seen;
    unsigned lr; int k=0; if(sscanf(l,"r%u = %n",&lr,&k)==1 && k>0 && lr<1024) track[lr]=-1; }
  return mask; }
static u64 g_mps_k[16384]; static u8 g_mps_v[16384];   /* what the pre-build translated: 1 seen, 2 read a constant buffer */
/* pre-built stand-ins for shaders translated without their constant values: (hash, stage, variant) -> program key */
typedef struct { u64 h, key; u32 key2; int stage; } FbEnt; static FbEnt g_fb[8192];
static void fb_put(u64 h, int stage, u32 key2, u64 key){ u32 i=(u32)(h^(h>>31)^key2)&8191; for(int n=0;n<8192;n++,i=(i+1)&8191){ FbEnt* e=&g_fb[i];
    if(!e->h || (e->h==h && e->stage==stage && e->key2==key2)){ e->h=h; e->stage=stage; e->key2=key2; e->key=key; return; } } }
static u64 fb_get(u64 h, int stage, u32 key2){ u32 i=(u32)(h^(h>>31)^key2)&8191; for(int n=0;n<8192;n++,i=(i+1)&8191){ FbEnt* e=&g_fb[i];
    if(!e->h) return 0; if(e->h==h && e->stage==stage && e->key2==key2) return e->key; } return 0; }
static void mp_seen_put(u64 h, int stage, int v){ u64 k=(h^((u64)(stage+1)<<60))|1; u32 i=(u32)(k^(k>>29))&16383; for(int n=0;n<16384;n++,i=(i+1)&16383){ if(!g_mps_k[i]){ g_mps_k[i]=k; g_mps_v[i]=(u8)v; return; } if(g_mps_k[i]==k){ g_mps_v[i]|=(u8)v; return; } } }
static int mp_seen(u64 h, int stage){ u64 k=(h^((u64)(stage+1)<<60))|1; u32 i=(u32)(k^(k>>29))&16383; for(int n=0;n<16384 && g_mps_k[i];n++,i=(i+1)&16383) if(g_mps_k[i]==k) return g_mps_v[i]; return 0; } static u32 g_mp_claimed, g_mp_joined; static u64 g_mp_wait_ns;
/* A draw's first use of a stage the pre-build has in hand. Still queued: the draw claims it and builds it as usual, the
   worker skips it (it used to be compiled twice, on the GPU thread and again on a worker). Compiling on a worker: the
   draw waits for that compile (sync draws) or skips until it is done (-1), instead of starting a second one from zero.
   1 = s->sp set, 0 = build it here, -1 = not ready */
static int mp_claim(u64 key, Sh* s){
  static int off=-1; if(off<0) off= getenv("SWR_NO_MP_CLAIM")!=NULL; if(off) return 0;
  for(int k=0;k<g_mpj_n;k++){ if(g_mpj[k].key!=key) continue; WJob* j=g_mpj[k].j;
    int z=0; if(__atomic_compare_exchange_n(&j->run,&z,2,0,__ATOMIC_ACQ_REL,__ATOMIC_ACQUIRE)){ g_mp_claimed++; g_mp_last_claim=key; return 0; }
    if(z==2) return 0;
    if(!__atomic_load_n(&j->state,__ATOMIC_ACQUIRE)){ if(!g_sync_draws) return -1;
      u64 t0=plat_ns(); while(!__atomic_load_n(&j->state,__ATOMIC_ACQUIRE)) plat_sleep_ns(100000); g_mp_wait_ns+=plat_ns()-t0; }
    if(j->state!=1 || !j->prog) return 0;
    s->sp=j->prog; s->uloc=ULOC_LAZY; g_mp_built++; g_mp_joined++;
    free(j->own_vs); free(j); g_mpj[k]=g_mpj[--g_mpj_n]; return 1; }
  return 0; }
/* for the first-draw log: where a shader the pre-build hadn't translated was */
/* A shader drawn before the scanner found it: the game is loading more, and in a new area it keeps doing so for a while
   (11 such shaders over 48 s in one session, 17-56 ms each, while the scanner looked every 5 s). Such a draw wakes it
   for a pass right away, so the ones loaded next are found before they are drawn. SWR_NO_SCAN_WAKE=1: off */
static volatile int g_mp_wake;
static const char* mp_why_unseen(u64 h, int stage){ static char w[96]; if(g_mp_on<=0) return "pre-build off";
  pm_lock(&g_mp_m); int at=-1; u64 t=0; for(u32 i=0;i<g_mp_n;i++) if(g_mp[i].h==h && g_mp[i].stage==stage){ at=(int)i; t=g_mp[i].t; break; } u32 nx=g_mp_next; pm_unlock(&g_mp_m);
  if(at<0){ snprintf(w,sizeof w,"pre-build never saw it: not found in GPU memory yet"); static int off=-1; if(off<0) off=getenv("SWR_NO_SCAN_WAKE")!=NULL; if(!off) __atomic_store_n(&g_mp_wake,1,__ATOMIC_RELEASE); }
  else snprintf(w,sizeof w,"pre-build never saw it: found %.1f s ago, %d ahead of it to translate",(plat_ns()-t)/1e9,(int)at-(int)nx);
  return w; }
/* A full pass reads every GPU buffer (about 300 MB in play, 110 ms on a Ryzen 7900X3D) and pushes the game's data out of
   the CPU caches: done every 5 s, that showed as a hitch every 5 s on CPUs with less cache. After the first passes a
   buffer is read again only when it is new, has held shaders, or its fingerprint (8 bytes of every 4 KB) changed; a
   full pass still runs every 12th pass (about a minute) and whenever a draw found a shader the scanner had missed.
   SWR_SCAN_FULL=1: every pass full, as before */
static u64 mp_fingerprint(const u8* p, u32 n){ u64 h=n; for(u32 o=0;o+8<=n;o+=4096){ u64 w; memcpy(&w,p+o,8); h=(h^w)*0x100000001B3ull; }
  u64 w; memcpy(&w,p+n-8,8); return (h^w)*0x100000001B3ull; }
static u64 g_scan_cap_bytes;   /* build 25: per-pass read cap with carryover (SWR_SCAN_CAP_MB, default 512, 0=unlimited) */
static void mp_scan_thread(void* arg){ plat_diag_role("shader-scan"); (void)arg; plat_thread_low_priority();
  { const char* e=getenv("SWR_SCAN_CAP_MB"); long mb=e&&e[0]? atol(e) : 512; g_scan_cap_bytes=(u64)mb<<20; }
  u64* seen=calloc(1u<<17,8); u32 nseen=0; if(!seen) return;
  static u64 b_addr[8192], b_fp[8192]; static u32 b_size[8192]; static u8 b_had[8192];
  int all=getenv("SWR_SCAN_FULL")!=NULL, woke=0;
  /* Adaptive full-pass backoff: a full pass reads every GPU buffer (GB-scale and seconds-long late in a
     session) and by then usually finds 0 new. After 2 consecutive 0-new full passes the full-pass interval
     widens 12 -> 48 -> 192 passes (capped); a pass that finds new shaders resets it to 12. A wake (a draw
     that missed the scanner) still forces an immediate full pass and resets the backoff.
     SWR_SCAN_BACKOFF=0: the old fixed %12 cadence. */
  int backoff=getenv("SWR_SCAN_BACKOFF")==NULL;
  u32 full_every=12, zero_streak=0; long next_full=10;
  /* Wake cooldown + shader-buffer gate (build 23 POC, 2026-12-19): in a new area a missed draw sets
     g_mp_wake and the next pass goes full right away; that fired repeatedly (11 misses/48 s logged) and
     each full pass is GB-scale late in a session. After a wake-triggered full pass, further wake
     responses wait SWR_WAKE_COOLDOWN_MS (default 20 s, 0 = off); the flag is kept during the cooldown so
     expiry still gets one full pass. Separately, changed passes now skip shader-holding buffers whose
     addr/size/fingerprint are unchanged (SWR_BHAD_GATE=0: old unconditional re-read); a shader truly
     rewritten in place is still caught by the wake -> full-pass net. */
  u64 wake_cd_ns=20000000000ull; { const char* e=getenv("SWR_WAKE_COOLDOWN_MS"); if(e) wake_cd_ns=(u64)atol(e)*1000000ull; }
  u64 last_wake_full=0;
  int bhad_gate=getenv("SWR_BHAD_GATE")==NULL;
  for(int pass=0;;pass++){
    int wcool= woke && wake_cd_ns && last_wake_full && plat_ns()-last_wake_full<wake_cd_ns;
    int full= all || (woke && !wcool) || pass<10 || (backoff? (long)pass>=next_full : pass%12==0);
    u64 ts=plat_ns(), bytes=0, skipped=0; u32 nbuf=0, nfound0=nseen;
    for(u32 h=1;h<8192;h++){ u64 a=nvmap_addr(h); u32 n=nvmap_size(h); if(!a || n<128) continue;
      MemBlock b; mem_query(a,&b); if(!(b.perm&PERM_R) || a<b.addr || a-b.addr+n>b.size) continue;
      const u8* buf=GP(a); u64 fp=mp_fingerprint(buf,n);
      if(g_scan_cap_bytes && bytes>=g_scan_cap_bytes) break;   /* deferred buffers stay stale and get read by the next pass */
      if(!full && b_addr[h]==a && b_size[h]==n && b_fp[h]==fp && (bhad_gate || !b_had[h])){ skipped+=n; continue; }
      b_addr[h]=a; b_size[h]=n; b_fp[h]=fp; bytes+=n; nbuf++;
      for(u64 o=0;o+128<=n;o+=4){ u32 w0; memcpy(&w0,buf+o,4); if(((w0>>5)&31)!=3 || ((w0&31)!=1 && (w0&31)!=2)) continue;
        u32 avail= n-o>0x10000? 0x10000 : (u32)(n-o), len=0; int ty=0; if(!shader_program_check(buf+o,avail,&len,&ty)) continue;
        int stage= ty==1? ST_VS : ty==5? ST_FS : -1; if(stage<0) continue; b_had[h]=1;
        u32 hl; u64 hh=shader_hash(buf+o,avail,&hl); u64 k=(hh^(u64)(stage+1))|1; u32 i=(u32)(k^(k>>31))&0x1FFFF;
        while(seen[i] && seen[i]!=k) i=(i+1)&0x1FFFF;
        if(seen[i] || nseen>=100000) continue; seen[i]=k; nseen++;
        u8* copy=malloc(avail); if(!copy) continue; memcpy(copy,buf+o,avail);
        pm_lock(&g_mp_m); if(g_mp_n==g_mp_cap){ g_mp_cap= g_mp_cap? g_mp_cap*2 : 1024; g_mp=realloc(g_mp,g_mp_cap*sizeof *g_mp); }
        g_mp[g_mp_n++]=(MemProg){copy,avail,stage,hh,plat_ns()}; pm_unlock(&g_mp_m); } }
    if(pass<4 || pass%60==0 || getenv("SWR_TRACE_SCAN")) LOG("shaders: scan pass %d (%s%s): %u buffers, %.0f MB read, %.0f MB unchanged, %.1f ms, %u new\n",pass,full? "full" : "changed",woke? ", woken" : "",
      nbuf,bytes/1048576.0,skipped/1048576.0,(plat_ns()-ts)/1e6,nseen-nfound0);
    if(full && backoff){ u32 nnew=nseen-nfound0;
      if(nnew || woke){ zero_streak=0; full_every=12; }
      else if(++zero_streak>=2 && full_every<192){ full_every= full_every>=48? 192 : 48;
        LOG("shaders: scan backoff: no new shaders in full passes, full-pass interval now %u passes (SWR_SCAN_BACKOFF=0: off)\n",full_every); }
      next_full=(long)pass+full_every; }
    if(full && woke) last_wake_full=plat_ns();   /* wake cooldown starts now (build 23) */
    woke=0;
    { u64 until=plat_ns()+(pass<10? 2000000000ull : 5000000000ull);   /* or sooner when a draw found a shader it had missed */
      while(plat_ns()<until){ if(__atomic_exchange_n(&g_mp_wake,0,__ATOMIC_ACQ_REL)){ if(wake_cd_ns && last_wake_full && plat_ns()-last_wake_full<wake_cd_ns){ __atomic_store_n(&g_mp_wake,1,__ATOMIC_RELAXED); { static u32 sup; if(++sup<=5 || sup%50==0) LOG("shaders: scan wake coalesced (%u so far, %llu ms cooldown)\n",sup,(unsigned long long)(wake_cd_ns/1000000ull)); } } else { woke=1; break; } } plat_sleep_ns(20000000); } } } }
static void mem_prebuild_step(void){
  if(g_mp_on<0){ g_mp_on= g_opt_prebuild && !g_gles && g_sep==1 && g_worker==1 && g_pcache>0 && !getenv("SWR_NO_MEM_PREBUILD");
    if(g_mp_on){ pm_init(&g_mp_m); if(!g_xs && plat_thread(mp_scan_thread,NULL,512*1024)) g_mp_on=0; }   /* extracting: the files are the scan */
    LOG("shaders: pre-build from GPU memory %s\n",g_mp_on? "on (shaders are built as soon as the game loads them, before it draws with them)" : "off"); }
  if(!g_mp_on) return;
  /* finished compiles: keep the program ready for the game's first draw */
  for(int k=0;k<g_mpj_n;){ int st=__atomic_load_n(&g_mpj[k].j->state,__ATOMIC_ACQUIRE); if(!st){ k++; continue; }
    WJob* j=g_mpj[k].j; if(st==1 && j->prog){ warm_stage_put(g_mpj[k].key,j->prog,ULOC_LAZY); g_mp_built++; } else if(st!=3) g_mp_failed++;
    free(j->own_vs); free(j); g_mpj[k]=g_mpj[--g_mpj_n]; }
  u64 t0=plat_ns();
  while(g_mpj_n<63 && plat_ns()-t0<1500000ull){   /* at most 1.5 ms of translating per loop (a slot kept for a variant) */
    pm_lock(&g_mp_m); MemProg mp= g_mp_next<g_mp_n? g_mp[g_mp_next++] : (MemProg){NULL,0,0}; pm_unlock(&g_mp_m);
    if(!mp.code) break;
    int stage=mp.stage; u32 hl; u64 h=shader_hash(mp.code,mp.avail,&hl);
    /* v 1: the integer-texture variant of a pixel shader. Which textures are integer comes from the bound TIC at the draw
       (fs_get_keyed), but in Metroid Prime 4 every one is a 2D texture the shader only fetches texels from (46 of 48 such
       slots; the light grid is one), so those slots are guessed integer and that variant is built instead, under the key2
       the draw computes (no integer targets: g_fs_rtk 0x5A5A0000). It was most of the first-draw compiles of a new area.
       Building both would add about 700 compiles to the 1900 of the first area, for the 2 in 48 guesses that are wrong */
    u32 vtm=0; int nv=1;   /* vertex shaders: vtm = the integer attributes (vs_guess_int_attrs), key2 is that mask */
    /* and the instanced variants this vertex shader was drawn with before (ia_hint_add), after those */
    int ihv[4], nh=0; if(stage==ST_VS && g_ia_bind){ ia_hints_load(); for(int q=0;q<g_iah_n && nh<4;q++) if(g_iah[q].h==h) ihv[nh++]=q; }
    for(int v=0;v<nv+nh;v++){
    g_mp_found++;
    ShaderInfo si; memset(&si,0,sizeof si); u32 key2=0; const IaHint* hv= v>=nv? &g_iah[ihv[v-nv]] : NULL;
    if(hv){ si.attr_int_mask=hv->ai; si.attr_sint_mask=hv->as; key2=vs_key2(hv->ai,hv->as,hv->iak); }
    else if(v && stage==ST_FS){ si.tex_int_mask=vtm; key2= vtm*0x9E3779B1u ^ 0x5A5A0000u; } else if(v){ si.attr_int_mask=vtm; key2=vtm; }
    g_sh_bind= stage==ST_VS? 0 : 4;
    u64 tk=translated_key(h,stage,key2,&si); Translated* c=translated_get(tk); char* src=NULL;
    if(c){ si=c->si; src=malloc(strlen(c->src)+1); strcpy(src,c->src); if(!v) mp_seen_put(h,stage,1); }
    else { trans_ndep=0; trans_overflow=0; g_shader_cb_read=pb_no_cb; g_vs_ia_req= hv? hv->iak : 0; src=shader_to_glsl(mp.code,mp.avail,stage,&si); g_vs_ia_req=0; g_shader_cb_read=sh_cb_read;
      if(hv) si.attr_sint_mask=hv->as;   /* as shader_get keeps it */
      if(!v) mp_seen_put(h,stage,trans_overflow? 3 : 1);
      if(!src || si.unsupported){ /* why, by the first instruction the translator lacks: logged with the summary */
        static char why[16][24]; static u32 nwhy[16]; const char* w= !src? "no GLSL" : si.first_unsupported; char op[24]; snprintf(op,sizeof op,"%.*s",(int)strcspn(w," "),w);
        int k=0; for(;k<16 && why[k][0] && strcmp(why[k],op);k++); if(k<16){ if(!why[k][0]) snprintf(why[k],24,"%s",op); nwhy[k]++; }
        if(getenv("SWR_TRACE_PREBUILD") || g_mp_failed%50==49){ char l[400]; int o=0; for(int q=0;q<16 && why[q][0];q++) o+=snprintf(l+o,sizeof l-o," %s:%u",why[q],nwhy[q]); LOG("shaders: pre-build: not translated, by first missing instruction:%s\n",l); }
        free(src); g_mp_failed++; break; }
      src=sh_post(src,stage); if(stage==ST_FS) src=sh_nan_guard(src); translated_save(tk,&si,src); }
    if(strstr(src,SH_ALL_CASES)){ free(src); break; }   /* a BRX table needs constant buffers: built at the draw (see the pre-build above) */
    if(!v && stage==ST_FS && !getenv("SWR_NO_PREBUILD_INTTEX")){ int nt=si.ntex<32? si.ntex : 32;
      for(int i=0;i<nt;i++){ ShTex* st=&si.tex[i]; if(st->type==1 && st->fetch_only && !st->shadow) vtm|=1u<<i; }
      if(vtm){ nv=2; free(src); g_mp_found--; continue; } }
    if(!v && stage==ST_VS && !getenv("SWR_NO_PREBUILD_INTTEX") && (vtm=vs_guess_int_attrs(src))){ nv=2; free(src); g_mp_found--; continue; }
    { static int dp=-1; if(dp<0) dp=getenv("SWR_DUMP_PREBUILD")!=NULL; if(dp && stage==ST_VS){ char fp[200]; plat_mkdir("captures"); plat_mkdir("captures/pb"); snprintf(fp,sizeof fp,"captures/pb/%016llx_vs.glsl",(unsigned long long)h); FILE* f=fopen(fp,"w"); if(f){ fputs(src,f); fclose(f); } } }
    if(g_xs){ free(src); g_mp_built++; continue; }   /* extracting: translated and stored, nothing compiled */
    if(stage==ST_VS) src=dlg_vs_xfb(src);
    Sh tmp; memset(&tmp,0,sizeof tmp); tmp.stage=stage; tmp.hash=h; tmp.src=src; u64 key=sh_key(&tmp);
    pack_add_sh(key,&tmp);
    { static int tsi=-1; if(tsi<0) tsi=getenv("SWR_TEST_STANDIN")!=NULL; if((!c && trans_overflow) || tsi) fb_put(h,stage,key2,key); }
    char bp[200]; snprintf(bp,sizeof bp,"shader_cache/%s_s%016llx.bin",g_pc_tag,(unsigned long long)key);
    WJob* j=calloc(1,sizeof *j); j->vs=src; j->own_vs=src; j->key=key; j->keep=1; j->sep=1; j->stype= stage==ST_VS? GL_VERTEX_SHADER : GL_FRAGMENT_SHADER;
    { FILE* t=fopen(bp,"rb"); if(t){ fclose(t); j->try_bin=1; snprintf(j->bin_path,sizeof j->bin_path,"%s",bp); g_mp_had++; } }   /* built before: the thread loads it */
    if(!wr_push(&wq_lo,j)){ free(src); free(j); g_mp_found--; break; }
    g_mpj[g_mpj_n++]=(MpJob){j,key,stage}; }
    free(mp.code); }
  g_mp_ns+=plat_ns()-t0;
  if(!g_xs && g_mp_found && g_mp_found==g_mp_built+g_mp_failed+g_mp_claimed && g_mp_logged!=g_mp_found){   /* extracting: its own summary */ g_mp_logged=g_mp_found;
    LOG("shaders: pre-build from GPU memory: %u programs ready (%u from the cache), %u failed; %.0f ms of translating on the GL thread; drawn before the pre-build got to them: %u built by the draw, %u joined a compile in progress (%.0f ms waited)\n",g_mp_built,g_mp_had,g_mp_failed,g_mp_ns/1e6,g_mp_claimed,g_mp_joined,g_mp_wait_ns/1e6); } }

#include "shader_extract.inc"

static FILE* g_rf; static u64 g_rf_t0;
static u64 g_fr_t0, g_fr_max; static int g_fr_slow; static u64 g_fr_shnew;
/* ---- dynamic res: move every RT to the new scale with a GPU copy */
/* UBO with 1/scale for gl_FragCoord math (shaders do uv = pos * 1/native size) */
static GLuint g_rs_ubo;

static void rs_update(void){ extern int g_rs_binding;
  if(!g_rs_ubo){ GLint mx=84; glGetIntegerv(GL_MAX_UNIFORM_BUFFER_BINDINGS,&mx); if(mx<2) return; g_rs_binding=mx-1; glGenBuffers(1,&g_rs_ubo); glBindBuffer(GL_UNIFORM_BUFFER,g_rs_ubo); glBufferData(GL_UNIFORM_BUFFER,32,NULL,GL_DYNAMIC_DRAW); }
  float v[8]={1.0f/g_scale,1.0f/g_scale,g_scale,0}; memcpy(&v[4],g_rs_mask,8); glBindBuffer(GL_UNIFORM_BUFFER,g_rs_ubo); glBufferSubData(GL_UNIFORM_BUFFER,0,32,v); glBindBufferBase(GL_UNIFORM_BUFFER,(GLuint)g_rs_binding,g_rs_ubo); }

static void rt_rescale(float ns){
  float old=g_scale; if(ns==old) return;
  glDisable(GL_SCISSOR_TEST); glDisable(GL_FRAMEBUFFER_SRGB); glColorMaski(0,1,1,1,1); glDepthMask(GL_TRUE); glStencilMaskSeparate(GL_FRONT_AND_BACK,0xFF);
  int n=0;
  /* parked aliases (gva ~0, alias set) come back through rt_texture without a size check: resize them too */
  for(int k=0;k<TEXH;k++) for(Tex* t=texh[k];t;t=t->next){ if(!t->is_rt || (t->gva==~0ull && !t->alias)) continue;
    u32 ow=(u32)(t->w*old+0.5f), oh=(u32)(t->h*old+0.5f), nw=(u32)(t->w*ns+0.5f), nh=(u32)(t->h*ns+0.5f); if(!ow) ow=1; if(!oh) oh=1; if(!nw) nw=1; if(!nh) nh=1;
    GLuint nt=0; glGenTextures(1,&nt); glBindTexture(GL_TEXTURE_2D,nt); glTexStorage2D(GL_TEXTURE_2D,1,t->f.ifmt,nw,nh);
    glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MAX_LEVEL,0); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MIN_FILTER,GL_LINEAR); glTexParameteri(GL_TEXTURE_2D,GL_TEXTURE_MAG_FILTER,GL_LINEAR);
    int ds= t->f.depth && t->f.fmt==GL_DEPTH_STENCIL;
    GLenum att= t->f.depth? (ds? GL_DEPTH_STENCIL_ATTACHMENT : GL_DEPTH_ATTACHMENT) : GL_COLOR_ATTACHMENT0;
    GLbitfield mask= t->f.depth? (GL_DEPTH_BUFFER_BIT|(ds? GL_STENCIL_BUFFER_BIT : 0)) : GL_COLOR_BUFFER_BIT;
    GLenum none=GL_NONE, c0=GL_COLOR_ATTACHMENT0;
    glBindFramebuffer(GL_READ_FRAMEBUFFER,g_rfbo); glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,0,0); glFramebufferTexture2D(GL_READ_FRAMEBUFFER,GL_DEPTH_STENCIL_ATTACHMENT,GL_TEXTURE_2D,0,0);
    glFramebufferTexture2D(GL_READ_FRAMEBUFFER,att,GL_TEXTURE_2D,t->id,0); glReadBuffer(t->f.depth? GL_NONE : GL_COLOR_ATTACHMENT0);
    glBindFramebuffer(GL_DRAW_FRAMEBUFFER,g_dfbo); glFramebufferTexture2D(GL_DRAW_FRAMEBUFFER,GL_COLOR_ATTACHMENT0,GL_TEXTURE_2D,0,0); glFramebufferTexture2D(GL_DRAW_FRAMEBUFFER,GL_DEPTH_STENCIL_ATTACHMENT,GL_TEXTURE_2D,0,0);
    glFramebufferTexture2D(GL_DRAW_FRAMEBUFFER,att,GL_TEXTURE_2D,nt,0); glDrawBuffers(1,t->f.depth? &none : &c0);
    glBlitFramebuffer(0,0,(GLint)ow,(GLint)oh,0,0,(GLint)nw,(GLint)nh,mask,(t->f.depth||t->f.is_int)? GL_NEAREST : GL_LINEAR);
    glFramebufferTexture2D(GL_READ_FRAMEBUFFER,att,GL_TEXTURE_2D,0,0); glFramebufferTexture2D(GL_DRAW_FRAMEBUFFER,att,GL_TEXTURE_2D,0,0);
    if(g_last_present_tex==t->id) g_last_present_tex=nt;
    glDeleteTextures(1,&t->id); t->id=nt; t->wgen++;
    if(t->crop){ glDeleteTextures(1,&t->crop->id); if(t->crop->view) glDeleteTextures(1,&t->crop->view); free(t->crop); t->crop=NULL; }
    /* assembled cubemaps/arrays/mip chains have scaled storage too: rebuild them at the new size */
    if(t->lay){ glDeleteTextures(1,&t->lay->id); if(t->lay->view) glDeleteTextures(1,&t->lay->view); free(t->lay); t->lay=NULL; }
    if(t->view){ glDeleteTextures(1,&t->view); t->view=0; }
    n++; }
  { GLenum c0=GL_COLOR_ATTACHMENT0; glBindFramebuffer(GL_READ_FRAMEBUFFER,g_rfbo); glReadBuffer(GL_COLOR_ATTACHMENT0); glBindFramebuffer(GL_DRAW_FRAMEBUFFER,g_dfbo); glDrawBuffers(1,&c0); }
  while(glGetError()!=GL_NO_ERROR){}
  g_scale=ns; rs_update(); g_fb_sig_ok=0; g_tmap_gen++; mb_reset(); state_dirty(); glBindFramebuffer(GL_FRAMEBUFFER,g_fbo);
  LOG("gpu: internal resolution %.0f%% -> %.0f%% (%d render targets)\n",old*100,ns*100,n);
  if(g_rf){ fprintf(g_rf,"   internal resolution %.0f%% -> %.0f%%\n",old*100,ns*100); fflush(g_rf); } }
static u64 rd_t0, rd_f0, rd_busy0, rd_cpu0, rd_swap; static int rd_hold, rd_up; static u64 rd_lastdown;

static void res_dyn_step(void){
  extern int g_opt_resdyn; extern float g_opt_resmin, g_opt_resf;
  if(!g_opt_resdyn || g_gles || !p_cis) return;
  u64 now=plat_ns(); extern u64 plat_thread_cpu_ns(void);
  if(!rd_t0){ rd_t0=now; rd_f0=g_frame; rd_busy0=g_gpu_busy; rd_cpu0=plat_thread_cpu_ns(); rd_swap=0; return; }
  u64 dt=now-rd_t0; if(dt<1000000000ull) return;
  double fps=(double)(g_frame-rd_f0)*1e9/dt, swapw=(double)rd_swap/dt, busy=(double)(g_gpu_busy-rd_busy0)/dt; u64 c=plat_thread_cpu_ns(); double cpu=(double)(c-rd_cpu0)/dt;
  rd_t0=now; rd_f0=g_frame; rd_busy0=g_gpu_busy; rd_cpu0=c; rd_swap=0;
  { static int tst=-1; if(tst<0) tst=getenv("SWR_RES_TEST")!=NULL; if(tst){ rt_rescale(g_scale>0.95f? 0.7f : 1.0f); return; } }   /* test: flip the scale back and forth */
  { /* compiling shaders / loading: those hitches aren't GPU load, don't drop res */
    static u64 last_new; u32 pend=__atomic_load_n(&wq_hi.t,__ATOMIC_RELAXED)-__atomic_load_n(&wq_hi.h,__ATOMIC_RELAXED);
    if(pend>0 || st_sh_new!=last_new){ last_new=st_sh_new; rd_hold=2; return; } }
  if(rd_hold>0){ rd_hold--; return; }
  float mx=g_opt_resf, mn=g_opt_resmin; if(mn>mx) mn=mx;
  /* GPU-bound if the GPU thread spends its time in swap or busy without using CPU */
  int gpu_bound= swapw>0.20 || (busy>0.90 && cpu<0.55*busy);
  int headroom= swapw<0.04 && busy<0.65;
  if(fps<28.5 && gpu_bound && g_scale>mn+0.01f){ float ns=g_scale-0.1f; if(ns<mn) ns=mn; rt_rescale(ns); rd_hold=2; rd_up=0; rd_lastdown=now; }
  else if(headroom && g_scale<mx-0.01f && now-rd_lastdown>20000000000ull){ if(++rd_up>=4){ float ns=g_scale+0.1f; if(ns>mx) ns=mx; rt_rescale(ns); rd_hold=3; rd_up=0; } }
  else rd_up=0; }

/* end of frame: was it slow, and where did the time go */
static u64 g_idle_ns;   /* GPU thread waiting for the game's next piece of work */
static void frame_stats(void){
  { /* load-screen detector: gameplay draws 200-700 times a frame; loading screens, fades and the intro's video a handful.
       Measured at the end of a frame, so it applies to the next one: after two light frames the next frame may wait for
       its shaders (nobody sees a hitch on a loading screen), including the first full frame when the area appears, so it
       appears whole. Budget per frame: 1 s after a real load (30+ light frames), 0.25 s after a short fade */
    static u64 ld; u64 nd=g_draws-ld; ld=g_draws; int light= nd<40;
    g_lf_run= light? g_lf_run+1 : 0; g_lf_light= g_lf_run>=2;
    g_lf_reveal= g_lf_run>=30;
    g_lf_wait_ns=0;
    static int was; if(g_lf_light!=was){ was=g_lf_light; static int said; if(said<40 && (g_mp_on>0 || !getenv_cached_nolw())){ said++; LOG("shaders: %s (%llu draws last frame)\n",g_lf_light? "light frames (loading or fade): new shaders are built now" : "full frames again: shaders only as needed",(unsigned long long)nd); } } }
  extern volatile unsigned long long g_glq_wait_ns, g_glq_waits; extern unsigned long long g_glq_wait_max; extern const char* g_glq_wait_what; static u64 l_gw, l_gn, l_idle, l_shh, l_sht, l_shr, l_sx, l_sgw;
  u64 now=plat_ns(); if(!g_fr_t0){ g_fr_t0=now; memset(g_tm,0,sizeof g_tm); g_fr_shnew=st_sh_new; l_gw=g_glq_wait_ns; l_gn=g_glq_waits; l_idle=g_idle_ns; return; }
  u64 dt=now-g_fr_t0; g_fr_t0=now; if(dt>g_fr_max) g_fr_max=dt;
  static u64 thr; if(!thr){ const char* e=getenv("SWR_SLOW_FRAME_MS"); thr= (e? (u64)atoi(e) : 50)*1000000ull; }   /* 50 ms: low-end PCs should show their drops too */
  if(dt>thr && g_rf && g_fr_slow<300){ g_fr_slow++; u32 pend=__atomic_load_n(&wq_hi.t,__ATOMIC_RELAXED)-__atomic_load_n(&wq_hi.h,__ATOMIC_RELAXED);
    fprintf(g_rf,"   slow frame %.0f ms at %.2f s (GPU thread: shaders %.0f+%.0f, state %.0f, textures %.0f, buffers %.0f, driver %.0f, present %.0f ms; waiting for the game %.0f ms, for the GL thread %.0f ms in %llu waits, longest %.0f ms in %s) new shaders %llu, queued %u; shaders: hashing %.0f, translating %.0f, cached translations %.0f, textures for keys %.0f, GL thread waits %.0f ms\n",
      dt/1e6,(now-g_upl_t0)/1e9,g_tm[TM_SH]/1e6,g_tm[TM_SHREADY]/1e6,g_tm[TM_STATE]/1e6,g_tm[TM_TEX]/1e6,(g_tm[TM_BUF]+g_tm[TM_CB]+g_tm[TM_GB])/1e6,g_tm[TM_DRAW]/1e6,g_tm[TM_SWAP]/1e6,
      (g_idle_ns-l_idle)/1e6,(g_glq_wait_ns-l_gw)/1e6,(unsigned long long)(g_glq_waits-l_gn),g_glq_wait_max/1e6,g_glq_wait_what? g_glq_wait_what : "-",(unsigned long long)(st_sh_new-g_fr_shnew),pend,
      (shader_hash_ns-l_shh)/1e6,(shader_translate_ns-l_sht)/1e6,(shader_reuse_ns-l_shr)/1e6,(g_sh_tex_ns-l_sx)/1e6,(g_sh_glw_ns-l_sgw)/1e6); }
  l_shh=shader_hash_ns; l_sht=shader_translate_ns; l_shr=shader_reuse_ns; l_sx=g_sh_tex_ns; l_sgw=g_sh_glw_ns;
  l_gw=g_glq_wait_ns; l_gn=g_glq_waits; l_idle=g_idle_ns; g_glq_wait_max=0; g_glq_wait_what=NULL;
  rd_swap+=g_tm[TM_SWAP];
  for(int k=0;k<TM_N;k++){ g_tmp[k]+=g_tm[k]; g_tm[k]=0; } g_fr_shnew=st_sh_new;
  { /* resolution edited in the ini while running: apply now */
    extern int g_opt_resdyn; extern float g_opt_resf; if(!g_opt_resdyn && !g_gles && p_cis && (g_scale>g_opt_resf+0.01f || g_scale<g_opt_resf-0.01f)) rt_rescale(g_opt_resf); }
  res_dyn_step(); }

static void gpu_thread(void* arg){ plat_diag_role("GPU-submit"); t_gpu_thread=1; if(getenv("SWR_PROFILE_RING_HOST")){ extern void plat_prof_mark_gpu(void); plat_prof_mark_gpu(); }   /* ring samples this thread too */
  (void)arg;
  { extern void plat_thread_high_priority(void); plat_thread_high_priority(); }
  { int qs=glq_start();   /* 1: GL lives on its own thread (context + fn pointers made there), 0: this thread */
    if(qs<0 || (qs==0 && (!backend_gl_create() || !swr_gl_load(backend_gl_proc)))){ WARN("No OpenGL 4.3: running without a graphics card\n"); g_gl=0; g_gl_ready=1; return; } }
  { extern int g_glsl_version, g_glsl_es; GLint mj=4, mn=3; glGetIntegerv(GL_MAJOR_VERSION,&mj); glGetIntegerv(GL_MINOR_VERSION,&mn); g_glsl_version= (mj>4||(mj==4&&mn>=4))? 440 : 430;
    const char* vs=(const char*)glGetString(GL_VERSION); if(vs && strstr(vs,"OpenGL ES")){ g_gles=1; g_glsl_es=1; }
    if(g_gles){ GLint n=0; glGetIntegerv(GL_NUM_EXTENSIONS,&n); typedef const GLubyte* (APIENTRY*GSI)(GLenum,GLuint); GSI gsi=(GSI)backend_gl_proc("glGetStringi");
      for(GLint k=0;k<n && gsi;k++){ const char* e=(const char*)gsi(GL_EXTENSIONS,(GLuint)k); if(!e) continue;
        if(!strcmp(e,"GL_KHR_texture_compression_astc_ldr")) g_has_astc=1;
        if(!strcmp(e,"GL_EXT_texture_compression_s3tc")) g_has_s3tc=1;
        if(!strcmp(e,"GL_EXT_texture_compression_rgtc")) g_has_rgtc=1;
        if(!strcmp(e,"GL_EXT_texture_compression_bptc")) g_has_bptc=1; }
      if(getenv("SWR_FORCE_DECODE")){ g_has_s3tc=g_has_rgtc=g_has_bptc=0; }
      LOG("GLES: native ASTC=%d, BC1-3=%d, BC4-5=%d, BC6-7=%d (the rest are decoded on the CPU)\n",g_has_astc,g_has_s3tc,g_has_rgtc,g_has_bptc); } }
  LOG("OpenGL: %s / %s / %s\n",(const char*)glGetString(GL_VENDOR),(const char*)glGetString(GL_RENDERER),(const char*)glGetString(GL_VERSION));
  { /* compile on the driver's threads so we don't freeze */
    g_par=0; int vl=0; GLint n=0; glGetIntegerv(GL_NUM_EXTENSIONS,&n); typedef const GLubyte* (APIENTRY*GSI2)(GLenum,GLuint); GSI2 gsi=(GSI2)backend_gl_proc("glGetStringi");
    for(GLint k=0;k<n && gsi;k++){ const char* e=(const char*)gsi(GL_EXTENSIONS,(GLuint)k); if(!e) continue;
      if(!strcmp(e,"GL_KHR_parallel_shader_compile")||!strcmp(e,"GL_ARB_parallel_shader_compile")) g_par=1;
      if(!strcmp(e,"GL_NV_texture_compression_vtc") && !getenv("SWR_NO_VTC")) g_vtc=1;
      if(!g_gles && !strcmp(e,"GL_KHR_texture_compression_astc_ldr") && getenv("SWR_ASTC_DRIVER")) g_has_astc=1;   /* desktop drivers emulate it on the GL thread */
      if(!strcmp(e,"GL_ARB_shader_viewport_layer_array")) vl|=1; if(!strcmp(e,"GL_AMD_vertex_shader_layer")) vl|=2; if(!strcmp(e,"GL_NV_viewport_array2")) vl|=4;
      if(!strcmp(e,"GL_ARB_shader_draw_parameters")) g_has_dp=1; }
    { extern int g_vs_layer_ext; g_vs_layer_ext= g_gles? 0 : (vl&1)? 1 : (vl&2)? 2 : (vl&4)? 3 : 0;
      LOG("gpu: render target layer from the vertex shader: %s\n",g_vs_layer_ext==1? "ARB_shader_viewport_layer_array" : g_vs_layer_ext==2? "AMD_vertex_shader_layer" : g_vs_layer_ext==3? "NV_viewport_array2" : "not available (drawn to layer 0)"); }
    if(g_vtc) LOG("gpu: GL_NV_texture_compression_vtc: S3TC 3D textures are reordered into its 4x4x4 blocks\n");
    if(!g_gles) LOG("ASTC textures: %s\n",g_has_astc && !getenv("SWR_ASTC_CPU")? "decoded by the GPU (fast, with mipmaps)" : "decoded on the CPU");
    if(getenv("SWR_SYNC_SHADERS")) g_par=0;
    if(g_par){ typedef void (APIENTRY*MSCT)(GLuint); MSCT f=(MSCT)backend_gl_proc("glMaxShaderCompilerThreadsKHR"); if(!f) f=(MSCT)backend_gl_proc("glMaxShaderCompilerThreadsARB"); if(f) f(0xFFFFFFFFu); }
    LOG("shaders: parallel compilation %s\n",g_par? "enabled (no stutter: anything still compiling is drawn as soon as it is ready)" : "not available in this driver"); }
  { GLint v[6]={0}; glGetIntegerv(0x8B4D,&v[0]); glGetIntegerv(0x8872,&v[1]); glGetIntegerv(0x8A2F,&v[2]); glGetIntegerv(0x8A2B,&v[3]); glGetIntegerv(0x8A2D,&v[4]); glGetIntegerv(0x826E,&v[5]);
    LOG("OpenGL limits: textures %d (per stage %d), UBO %d (VS %d, FS %d), uniform locations %d\n",v[0],v[1],v[2],v[3],v[4],v[5]);
    GLint sb[4]={0}; glGetIntegerv(0x90DD,&sb[0]); glGetIntegerv(0x90D6,&sb[1]); glGetIntegerv(0x90DA,&sb[2]); glGetIntegerv(0x90D7,&sb[3]);   /* bindings, VS, FS, GS blocks */
    g_gbuf_max= !g_gles && sb[0]>=48 && sb[1]>=16 && sb[2]>=16? 16 : 8;
    LOG("OpenGL limits: storage buffers %d bindings (VS %d, FS %d, GS %d): up to %d per draw stage\n",sb[0],sb[1],sb[2],sb[3],g_gbuf_max);
    /* instanced attributes read by the vertex shader (shader.h): radeonsi (Mesa's AMD driver, the Steam Deck's too).
       Bindings 48-63, above the global buffers'. SWR_INSTANCE_FETCH=0 off, =1 on with any driver */
    { const char* rn=(const char*)glGetString(GL_RENDERER); const char* e=getenv("SWR_INSTANCE_FETCH");
      int want= e? atoi(e)!=0 : (rn && strstr(rn,"radeonsi")!=NULL);
      if(want && !g_gles && g_has_dp && sb[0]>=64 && sb[1]>=4){ g_ia_bind=48; g_vs_ssbo_max= sb[1]<16? sb[1] : 16;
        if(!ia_selftest()){ g_ia_bind=0; LOG("gpu: instanced vertex attributes keep the hardware divisor (the shader's reading didn't match it)\n"); }
        else LOG("gpu: instanced vertex attributes are read by the vertex shader (the driver would compile a variant at the first draw)\n"); }
      else if(want) LOG("gpu: instanced vertex attributes keep the hardware divisor (needs ARB_shader_draw_parameters and 64 storage-buffer bindings)\n"); } }
  if(g_verbose>=2){ typedef void (APIENTRY*DBGCB)(GLDEBUGPROC,const void*); DBGCB f=(DBGCB)backend_gl_proc("glDebugMessageCallback"); if(f){ glEnable(GL_DEBUG_OUTPUT); f(gl_dbg,NULL); } }
  glGenFramebuffers(1,&g_fbo); glGenFramebuffers(1,&g_rfbo); glGenFramebuffers(1,&g_dfbo); glGenVertexArrays(1,&g_vao); glGenVertexArrays(1,&g_scratch_vao); glGenBuffers(32,g_vbuf); glGenBuffers(1,&g_ibuf);
  for(int s=0;s<5;s++) glGenBuffers(18,g_ubuf[s]);
  { GLuint a=compile(GL_VERTEX_SHADER,g_gles? BLIT_VS_ES : BLIT_VS,NULL,0), b=compile(GL_FRAGMENT_SHADER,g_gles? BLIT_FS_ES : BLIT_FS,NULL,0); g_blit_prog=link2(a,b,0); }
  if(!g_gles){ GLuint a=compile(GL_VERTEX_SHADER,BLIT_VS,NULL,0), b=compile(GL_FRAGMENT_SHADER,DOWN_FS,NULL,0); g_down_prog=link2(a,b,0);
    if(g_down_prog){ g_down_xf=glGetUniformLocation(g_down_prog,"xf"); g_down_px=glGetUniformLocation(g_down_prog,"px"); } }
  if(!g_gles){ glEnable(GL_FRAMEBUFFER_SRGB); glDisable(GL_FRAMEBUFFER_SRGB); glEnable(0x8642); }   /* GL_PROGRAM_POINT_SIZE, gl_PointSize comes from the shader */
  { extern float g_opt_resf; g_scale=g_opt_resf; if(g_scale!=1.0f) LOG("internal resolution x%.2f\n",g_scale); }
  rs_update();
  worker_start();
  sep_init();
  mb_init(); ur_init();
  if(!g_gles && !getenv("SWR_NO_CLIPCONTROL")) p_clip=(PFNGLCLIPCONTROLPROC)backend_gl_proc("glClipControl");
  if(!g_gles && !getenv("SWR_NO_TEXVIEW")) p_tview=(PFNGLTEXTUREVIEWPROC)backend_gl_proc("glTextureView");
  if(!g_gles) lsfg_init();
  p_cis=(PFNGLCOPYIMAGESUBDATAPROC)backend_gl_proc("glCopyImageSubData");
  gl_selftest(); state_dirty(); mb_reset();
  LOG("gpu: native 0..1 depth %s, texture views %s\n",p_clip? "yes" : "no",p_tview? "yes" : "no");
  LOG("gpu: texture multi-bind %s, persistent constant ring %s\n",p_bt? "yes" : "no",g_ur_ptr? "yes" : "no");
  warm_load();
  prebuild_shaders();
  if(g_xs){ g_gl=1; g_gl_ready=1; xs_run(); }   /* --extract-shaders: translate the game files' shaders, then main.c exits */
  FILE*work_trace=NULL;const char*work_path=getenv("SWR_TRACE_GPU_WORK");
  if(work_path&&work_path[0]){work_trace=fopen(work_path,"w");if(work_trace)fprintf(work_trace,"kind,frame,queued_ns,dequeued_ns,finished_ns,queue_ms,execute_ms,cpu_ms\n");}
  unsigned work_trace_rows=0;
  gs_start();   /* SWR_SAMPLE_GPU */
  g_gl=1; g_gl_ready=1;
  for(;;){
    warm_step(); mem_prebuild_step();
    { /* loading screens etc: log how long we went without a new image */
      static u64 lp_t, lp_f; u64 tn=plat_ns(); if(g_frame!=lp_f){ if(lp_t && tn-lp_t>1500000000ull && g_rf){ fprintf(g_rf,"   -> %.1f s without a new image (loading or waiting)\n",(double)(tn-lp_t)/1e9); fflush(g_rf); } lp_f=g_frame; lp_t=tn; } }
    { static u64 next_st; u64 now=plat_ns(); if(!next_st) next_st=now+5000000000ull;
      if(now>=next_st){ static int nst; nst++; next_st=now+5000000000ull;
        extern volatile u64 g_gpu_submits; extern int g_frames; extern volatile u64 g_dma_copies; extern volatile u64 g_compute_launches;
        LOG("gpu: frames=%d submits=%llu draws=%llu (drawn %llu, no shader %llu, failed shader %llu, no program %llu, no target %llu) clears=%llu shaders=%llu present: rt=%llu cpu=%llu | textures ok=%llu rt=%llu null=%llu type-mismatch=%llu, dma copies=%llu, compute=%llu, waiting for shader=%llu\n",
          g_frames,(unsigned long long)g_gpu_submits,(unsigned long long)g_draws,(unsigned long long)st_drawn,(unsigned long long)st_noshader,(unsigned long long)st_shfail,(unsigned long long)st_noprog,(unsigned long long)st_nort,
          (unsigned long long)st_clears,(unsigned long long)st_shaders,(unsigned long long)st_pres_rt,(unsigned long long)st_pres_cpu,
          (unsigned long long)st_tex_ok,(unsigned long long)st_tex_rt,(unsigned long long)st_tex_null,(unsigned long long)st_tex_mismatch,(unsigned long long)g_dma_copies,(unsigned long long)g_compute_launches,(unsigned long long)st_compiling);
        static u64 last_frames_pf;
        { static u64 last_t, last_cpu, last_frames; u64 cpu_now=plat_thread_cpu_ns(),dt=now-last_t; if(last_t && dt){
            LOG("performance: %.1f FPS, GPU thread CPU busy %d%% (host rendering-thread CPU time; not hardware GPU utilization)\n",
              (double)(g_frame-last_frames)*1e9/(double)dt,(int)((cpu_now-last_cpu)*100/dt)); }
          last_t=now; last_cpu=cpu_now; last_frames=g_frame; }
          { /* performance.txt: compact summary for diagnosing on someone else's PC */
            static u64 l_now, l_pcpu, l_gcpu, l_cn, l_cns, l_fr2, l_skip, l_dr2; FILE* rf=g_rf; u64 t_start=g_rf_t0; if(!rf){ rf=g_rf=fopen("performance.txt","w"); t_start=g_rf_t0=now; if(rf){ extern int plat_ncpu(void);
                fprintf(rf,"SwitchRecomp - performance (each line = last few seconds). CPU: %d logical processors. GPU: %s\n",plat_ncpu(),(const char*)glGetString(GL_RENDERER));
                { extern int g_code_tcc; if(g_code_tcc) fprintf(rf,"WARNING: the game code was compiled with TCC and runs several times slower than with GCC. Recompile with GCC.\n"); }
                fprintf(rf,"CPU accounting: 1.000 logical-core equivalents = one logical processor fully busy during the interval.\n");
                fprintf(rf," sec |  FPS | process CPU (logical-core equivalents) | GPU thread CPU (percent of one core) | draws/frame | shaders compiled (avg ms, max) | draws waiting for shader\n"); } }
            u64 pc=plat_process_cpu_ns(), gc=plat_thread_cpu_ns(); u64 dtn=now-l_now;
            if(rf && l_now && dtn){ extern int plat_ncpu(void); u64 cn=g_cmp_n-l_cn, cns=g_cmp_ns-l_cns; u64 frn=g_frame-l_fr2;
              fprintf(rf,"%4llu | %4.1f | %.3f core equivalents | %3d%% | %6llu | %4llu (%5.1f, %5.1f) | %llu\n",(unsigned long long)((now-t_start)/1000000000ull),(double)frn*1e9/(double)dtn,
                (double)(pc-l_pcpu)/dtn,(int)((gc-l_gcpu)*100/dtn),(unsigned long long)(frn? (st_drawn-l_dr2)/frn : 0),(unsigned long long)cn,cn? (double)cns/cn/1e6 : 0.0,(double)g_cmp_max/1e6,(unsigned long long)(st_compiling-l_skip));
              { double fr= frn? (double)frn : 1.0; static u64 l_bn, l_bns, l_csw;
                fprintf(rf,"      GPU thread breakdown (ms per frame): shaders %.1f + load %.1f | state %.1f | textures %.1f | buffers %.1f (constants %.1f, storage %.1f, vertices %.1f, compute waits %.1f) | driver draw %.1f | present/wait GPU %.1f | slowest frame %.0f ms | cache binaries %llu (%.1f ms)\n",
                  g_tmp[TM_SH]/1e6/fr,g_tmp[TM_SHREADY]/1e6/fr,g_tmp[TM_STATE]/1e6/fr,g_tmp[TM_TEX]/1e6/fr,(g_tmp[TM_BUF]+g_tmp[TM_CB]+g_tmp[TM_GB])/1e6/fr,
                  g_tmp[TM_CB]/1e6/fr,g_tmp[TM_GB]/1e6/fr,g_tmp[TM_BUF]/1e6/fr,(double)(st_cs_sync_ns-l_csw)/1e6/fr,g_tmp[TM_DRAW]/1e6/fr,g_tmp[TM_SWAP]/1e6/fr,g_fr_max/1e6,
                  (unsigned long long)(g_bin_n-l_bn),(g_bin_n-l_bn)? (double)(g_bin_ns-l_bns)/(g_bin_n-l_bn)/1e6 : 0.0);
                l_bn=g_bin_n; l_bns=g_bin_ns; l_csw=st_cs_sync_ns; memset(g_tmp,0,sizeof g_tmp); g_fr_max=0;
                {extern volatile u64 g_fs_read_ns,g_fs_lock_ns,g_fs_open_ns,g_fs_read_calls,g_fs_read_bytes,g_guest_poll_ns,g_guest_poll_calls;
                  static u64 io0,lock0,open0,call0,bytes0,poll0,pcall0;
                  u64 io=g_fs_read_ns,lk=g_fs_lock_ns,op=g_fs_open_ns,n=g_fs_read_calls,by=g_fs_read_bytes,po=g_guest_poll_ns,pn=g_guest_poll_calls;
                  fprintf(rf,"      asset IO: %llu calls, %.1f MB, %.1f ms total, %.1f ms lock wait, %.1f ms open; main load-group sleeps: %llu / %.1f ms; warmed programs used %u/%u\n",(unsigned long long)(n-call0),(by-bytes0)/1048576.0,(io-io0)/1e6,(lk-lock0)/1e6,(op-open0)/1e6,(unsigned long long)(pn-pcall0),(po-poll0)/1e6,warm_stage_used,warm_stage_count);fprintf(rf,"      translated shader cache: %u reused / %u stored, %u of them read from the extracted shaders\n",translated_hits,translated_count,g_xs_loaded);{static u64 ha0,tr0,re0,un0;fprintf(rf,"      shader work totals: hash %.2f ms, translate %.2f ms, reuse %.2f ms, uniform query %.2f ms\n",(shader_hash_ns-ha0)/1e6,(shader_translate_ns-tr0)/1e6,(shader_reuse_ns-re0)/1e6,(shader_uniform_ns-un0)/1e6);ha0=shader_hash_ns;tr0=shader_translate_ns;re0=shader_reuse_ns;un0=shader_uniform_ns;}{static u64 na0,nb0,nw0;fprintf(rf,"      GL object names: %llu allocated, %llu queue round trips, %.2f ms waiting\n",(unsigned long long)(name_allocations-na0),(unsigned long long)(name_batches-nb0),(name_wait_ns-nw0)/1e6);na0=name_allocations;nb0=name_batches;nw0=name_wait_ns;}
                  {static u64 previous[5]; double elapsed[5]; extern int g_frames,g_opt_fps; static int previous_presented; int presented=g_frames; fprintf(rf,"      frame cap: active fps_limit=%d, guest presents=%d, GPU presents=%llu in %.3f seconds\n",g_opt_fps,presented-previous_presented,(unsigned long long)frn,dtn/1e9); previous_presented=presented; {static u64 sc0,sn0;fprintf(rf,"      sampler name requests: %llu calls, %.2f ms\n",(unsigned long long)(sampler_query_calls-sc0),(sampler_query_ns-sn0)/1e6);sc0=sampler_query_calls;sn0=sampler_query_ns;} {static u64 last_total,last_names,last_storage,last_calls;fprintf(rf,"      texture creation: %llu objects, %.2f ms total, %.2f names/bind, %.2f storage submission\n",(unsigned long long)(tex_creation_calls-last_calls),(tex_creation_ns-last_total)/1e6,(tex_creation_names_ns-last_names)/1e6,(tex_creation_storage_ns-last_storage)/1e6);last_total=tex_creation_ns;last_names=tex_creation_names_ns;last_storage=tex_creation_storage_ns;last_calls=tex_creation_calls;} {static u64 previous_allocations;fprintf(rf,"      upload scratch: %llu allocation calls, %.1f MB retained\n",(unsigned long long)(upload_allocations-previous_allocations),(upload_linear.capacity+upload_source.capacity+upload_decoded.capacity)/1048576.0);previous_allocations=upload_allocations;} for(int j=0;j<5;j++){elapsed[j]=(tex_stage_totals[j]-previous[j])/1e6; previous[j]=tex_stage_totals[j];} fprintf(rf,"      texture upload totals: %.2f ms, read %.2f, unpack %.2f, decode %.2f, driver %.2f\n",elapsed[0],elapsed[1],elapsed[2],elapsed[3],elapsed[4]);}
                  io0=io;lock0=lk;open0=op;call0=n;bytes0=by;poll0=po;pcall0=pn;}
                { static u64 l_lg, l_lns; u64 ng=st_lsfg_gen-l_lg; if(ng){ fprintf(rf,"      frame generation (LSFG): +%llu frames -> %.1f FPS on screen, %.1f ms of GPU thread per generated frame\n",
                    (unsigned long long)ng,(double)(frn+ng)*1e9/(double)dtn,(double)(st_lsfg_ns-l_lns)/(double)ng/1e6); } l_lg=st_lsfg_gen; l_lns=st_lsfg_ns; } }
              fflush(rf); g_cmp_max=0; }
            plat_thread_cpu_report(rf,now,!l_now);
            l_now=now; l_pcpu=pc; l_gcpu=gc; l_cn=g_cmp_n; l_cns=g_cmp_ns; l_fr2=g_frame; l_skip=st_compiling; l_dr2=st_drawn; }
          { static u64 l_cbs, l_cbb, l_vbh, l_vbu, l_tex, l_dr; u64 fr=g_frame-last_frames_pf; if(!fr) fr=1;
            static u64 l_shf, l_sh, l_fbs, l_tbs, l_urw, l_tck, l_ss, l_dm, l_csg, l_css, l_csn, l_th, l_tm; extern u64 g_draws_merged;
            { static u64 l_c, l_u; static u64 l1,l2,l3,l4,l5,l6,l7,l8;
              LOG("texture time per frame: change checks %.2f, uploads %.2f | lookups %.2f (crops %.2f, layered %.2f, volumes %.2f), prefilter %.2f, rest %.2f, samplers %.2f, binds %.2f ms\n",(st_tchk_ns-l_c)/1e6/fr,(st_tupl_ns-l_u)/1e6/fr,
                (st_tb_lookup-l1)/1e6/fr,(st_tb_crop-l5)/1e6/fr,(st_tb_lay-l6)/1e6/fr,(st_tb_vol-l7)/1e6/fr,(st_tb_pre-l8)/1e6/fr,(st_tb_rest-l2)/1e6/fr,(st_tb_samp-l3)/1e6/fr,(st_tb_bind-l4)/1e6/fr);
              { static u32 l_calls, l_copies, l_defer; if(g_lay_calls!=l_calls || g_lay_defer!=l_defer) LOG("gpu: layered lookups %u, copies issued %u, %u deferred to the next frame by the budget since the last line (SWR_LAY_CAP=%s SWR_LAY_MS=%s)\n", g_lay_calls-l_calls, g_lay_copy_tot-l_copies, g_lay_defer-l_defer, getenv("SWR_LAY_CAP")?getenv("SWR_LAY_CAP"):"96", getenv("SWR_LAY_MS")?getenv("SWR_LAY_MS"):"250"); l_calls=g_lay_calls; l_copies=g_lay_copy_tot; l_defer=g_lay_defer; }
              l_c=st_tchk_ns; l_u=st_tupl_ns; l1=st_tb_lookup; l2=st_tb_rest; l3=st_tb_samp; l4=st_tb_bind; l5=st_tb_crop; l6=st_tb_lay; l7=st_tb_vol; l8=st_tb_pre; }
            LOG("per-frame profile: %llu draws | constants: %.1f KB copied, %llu reused | vertices/indices: %.1f KB checked, %.1f KB uploaded | textures: %.1f KB checked, %.1f KB uploaded | shaders via fast cache %llu/%llu | same fbo %llu, same textures %llu, same state %llu, ring waits %llu, merged instances %llu | compute: %llu GPU copies, %llu waits (%.1f ms) | texture lookups reused %.0f%%\n",
              (unsigned long long)((st_drawn-l_dr)/fr),(double)(st_cb_bytes-l_cbb)/1024.0/fr,(unsigned long long)((st_cb_skip-l_cbs)/fr),(double)(st_vb_hashed-l_vbh)/1024.0/fr,(double)(st_vb_up-l_vbu)/1024.0/fr,
              (double)(st_tex_chk-l_tck)/1024.0/fr,(double)(st_tex_up-l_tex)/1024.0/fr,(unsigned long long)((st_sh_fast-l_shf)/fr),(unsigned long long)((st_shaders-l_sh)/fr),
              (unsigned long long)((st_fb_skip-l_fbs)/fr),(unsigned long long)((st_tb_skip-l_tbs)/fr),(unsigned long long)((st_state_skip-l_ss)/fr),(unsigned long long)(st_ur_wait-l_urw),(unsigned long long)((g_draws_merged-l_dm)/fr),
              (unsigned long long)((st_cs_gpucopy-l_csg)/fr),(unsigned long long)((st_cs_sync-l_css)/fr),(double)(st_cs_sync_ns-l_csn)/1e6/fr,
              (st_tdc_hit-l_th)+(st_tdc_miss-l_tm)? 100.0*(st_tdc_hit-l_th)/(double)((st_tdc_hit-l_th)+(st_tdc_miss-l_tm)) : 0.0);
            l_th=st_tdc_hit; l_tm=st_tdc_miss;
            l_csg=st_cs_gpucopy; l_css=st_cs_sync; l_csn=st_cs_sync_ns;
            l_dm=g_draws_merged; l_shf=st_sh_fast; l_sh=st_shaders; l_fbs=st_fb_skip; l_tbs=st_tb_skip; l_urw=st_ur_wait; l_tck=st_tex_chk; l_ss=st_state_skip;
            l_cbs=st_cb_skip; l_cbb=st_cb_bytes; l_vbh=st_vb_hashed; l_vbu=st_vb_up; l_tex=st_tex_up; l_dr=st_drawn; last_frames_pf=g_frame; } } }
    lsfg_pump();
    i64 to_=100000000; if(g_lfn){ u64 nw=plat_ns(); to_= g_lfq[0].t>nw? (i64)(g_lfq[0].t-nw) : 0; if(to_<200000) to_=200000; }
#ifdef _WIN32
    if(g_rec_exit==1){ rec_stop(); g_rec_exit=2; }
    if(g_rec_toggle && g_rec_on){ g_rec_toggle=0; rec_stop(); }   /* let F7 stop even when nothing is being presented */
#endif
    if(cs_inflight()){ cs_complete(0); if(cs_inflight() && to_>1000000) to_=1000000; }
    Work w; u64 qw0=plat_ns(); int got=q_pop(&w,to_); g_idle_ns+=plat_ns()-qw0; if(!got){ lsfg_pump(); continue; }
    u64 t_busy0=plat_ns(),work_cpu=work_trace?plat_thread_cpu_ns():0;u32 work_frame=g_frame;
    { extern volatile u64 g_gpu_work_t0; __atomic_store_n(&g_gpu_work_t0,t_busy0,__ATOMIC_RELEASE); }   /* main.c clock_hold: GPU work in progress */
    switch(w.kind){
      case WK_SUBMIT: g_submit_epoch++; ww_poll(); { extern volatile u64 g_gpu_sub_ns; static u32 fr=~0u; if(fr!=g_frame || !g_gpu_sub_ns){ fr=g_frame; g_gpu_sub_ns=w.sub_ns; } }   /* stamp the whole frame with the time of its first submit */ { extern u64 guest_ns(void); u64 q0=guest_ns(), p0=plat_ns(); gpu_submit_now(w.ent,w.n,w.syncpt); u64 pd=plat_ns()-p0; static int said;
        if(said<60 && (q0-w.sub_ns>30000000ull || pd>30000000ull)){ said++; LOG("gpu: submit on syncpoint %u waited %.1f ms in the queue, took %.1f ms (%u entries)\n",w.syncpt,(q0-w.sub_ns)/1e6,pd/1e6,w.n); } }
        cs_kick_async(); free(w.ent); cs_submit_done(w.syncpt,w.incs); break;
      case WK_PRESENT_CPU: trace_note("PRESENT CPU image %dx%d\n",w.w,w.h); present_cpu(w.px,w.w,w.h); free(w.px); g_frame++; pc_step(); aj_drain(); gw_sync(); gw_writeback(); oq_poll(); bp_trim(); gpu_evict_step(); frame_stats(); trace_frame(); break;
      case WK_PRESENT_ADDR: if(!present_addr(w.addr,w.w,w.h)){ extern void vi_convert_cpu(u64 a, u32 w, u32 h, u32 pitch, u32 layout, u32 bhl, u32 fmt, u32* out);
          u32* px=malloc((size_t)w.w*w.h*4); vi_convert_cpu(w.addr,w.w,w.h,w.n,(w.fmt>>8)&15,(w.fmt>>12)&15,w.fmt&0xFF,px); present_cpu(px,w.w,w.h); free(px); } g_frame++; pc_step(); dlg_frame(); aj_drain(); gw_sync(); gw_writeback(); oq_poll(); bp_trim(); gpu_evict_step(); frame_stats(); trace_frame(); break;
      case WK_SYNC: pm_lock(&g_ql);__atomic_store_n(w.done,1,__ATOMIC_RELEASE);pc_broadcast(&g_frame_consumed_cv);pm_unlock(&g_ql);break;
      case WK_DUMP: dump_rts(); g_tr_arm=1; break;
      case WK_SHOT: do_screenshot(w.path[0]? w.path : NULL); __atomic_store_n(&g_shot_done,w.n,__ATOMIC_SEQ_CST); break;
    }
    { extern volatile u64 g_gpu_work_t0; extern void clock_hold_release(void); __atomic_store_n(&g_gpu_work_t0,0,__ATOMIC_RELEASE); clock_hold_release(); }
    u64 finished=plat_ns();g_gpu_busy+=finished-t_busy0;
    if(work_trace){u64 cpu=plat_thread_cpu_ns()-work_cpu;
      fprintf(work_trace,"%d,%u,%llu,%llu,%llu,%.6f,%.6f,%.6f\n",w.kind,work_frame,(unsigned long long)w.queued_ns,(unsigned long long)t_busy0,(unsigned long long)finished,(t_busy0-w.queued_ns)/1e6,(finished-t_busy0)/1e6,cpu/1e6);
      if((++work_trace_rows&255)==0)fflush(work_trace);
    }
  }
}

void gpu_gl_start(void){
  trace_work_enabled=getenv("SWR_TRACE_GPU_WORK")!=NULL;
  pm_init(&g_ql); pc_init(&g_qcv); pc_init(&g_qspace);pc_init(&g_frame_consumed_cv);
  gl_frontend_available=1;
  if(plat_thread(gpu_thread,NULL,64u<<20)) fatal("could not create the GPU thread");
  while(!g_gl_ready) plat_sleep_ns(1000000);
}

int gpu_gl_present_pacing(void){
#if defined(_WIN32)
  extern int g_present_pacing_candidate,g_opt_fps,g_opt_vsync,g_lsfg_opt;extern volatile int g_vt_on,g_rec_active;
  return g_present_pacing_candidate&&g_gl&&glq_active()&&g_opt_fps&&!g_opt_vsync&&!g_lsfg_opt&&!g_vt_on&&!g_rec_active;
#else
  return 0;
#endif
}
void gpu_gl_frame_consumed(void){
  volatile int consumed=0;Work marker;memset(&marker,0,sizeof marker);marker.kind=WK_SYNC;marker.done=&consumed;q_push(&marker);
  pm_lock(&g_ql);while(!__atomic_load_n(&consumed,__ATOMIC_ACQUIRE))pc_wait(&g_frame_consumed_cv,&g_ql,-1);pm_unlock(&g_ql);
}
/* requests from other threads */
int gpu_async_submit(u64* e, u32 n, u32 syncpt, u32 incs){
  if(!g_gl) return 0;
  Work w; memset(&w,0,sizeof w); w.kind=WK_SUBMIT; { extern u64 guest_ns(void); w.sub_ns=guest_ns(); } w.ent=malloc((size_t)n*8+8); memcpy(w.ent,e,(size_t)n*8); w.n=n; w.syncpt=syncpt; w.incs=incs; q_push(&w); return 1; }

void gpu_gl_present_cpu(const u32* px, int w, int h, int stride){
  if(!g_gl) return;
  Work k; memset(&k,0,sizeof k); k.kind=WK_PRESENT_CPU; k.px=malloc((size_t)w*h*4); for(int y=0;y<h;y++) memcpy(k.px+(size_t)y*w,px+(size_t)y*stride,(size_t)w*4); k.w=w; k.h=h; q_push(&k); }

void gpu_gl_present_buffer(u64 cpu_addr, u32 w, u32 h, u32 pitch, u32 layout, u32 bhl, u32 fmt){
  Work k; memset(&k,0,sizeof k); k.kind=WK_PRESENT_ADDR; k.addr=cpu_addr; k.w=(int)w; k.h=(int)h; k.fmt=fmt|(layout<<8)|(bhl<<12); k.n=pitch; q_push(&k); }

u64 gpu_gl_screenshot(const char* path){
  { extern int g_snxvk_on; extern u64 snxvk_screenshot(const char*); if(g_snxvk_on) return snxvk_screenshot(path); }   /* renderer=vulkan_native */
  if(!g_gl) return 0;
  /* wait on a sequence number, not a flag on this stack: after a timeout the GPU thread would
     write into a stack frame that is gone */
  static u32 seq; u32 my=++seq;
  Work k; memset(&k,0,sizeof k); k.kind=WK_SHOT; k.n=my; if(path) strncpy(k.path,path,255); q_push(&k);
  u64 t0=plat_ns(); while((i32)(__atomic_load_n(&g_shot_done,__ATOMIC_SEQ_CST)-my)<0 && plat_ns()-t0<30000000000ull) plat_sleep_ns(2000000);
  return g_last_shot_hash; }

void gpu_gl_dump_rts(void){ if(!g_gl) return; Work k; memset(&k,0,sizeof k); k.kind=WK_DUMP; q_push(&k); }

/* ============================================================ compute (Kepler compute class, QMD)
   SMO fires ~25 dispatches a frame (particles, sims) touching global memory and a 3D texture.
   QMD -> compute GLSL, bind cbufs, textures and ssbos ({addr,size} in c0), and copy whatever got written
   back to guest memory afterwards. */
/* compute output goes GPU-side into a staging buffer and is read back in one go: before the next draw,
   at the end of the submit, or earlier if another dispatch reads that memory */
static GLuint g_cs_stage; static u32 g_cs_stage_cap, g_cs_stage_used; static int g_cs_npend;
static struct { u64 addr; u32 off, size; } g_cs_pend[256];

/* readback is async: at the end of each submit the staging copy gets a fence and we pick it up when it's
   signaled. only an actual read of that memory (draw, texture, DMA, another compute) has to wait */
typedef struct { u64 addr; u32 off, size; } CsPend;
static struct { GLuint buf; u32 cap, used; GLsync fence; int n; CsPend p[256]; } g_cs_fl;   /* in flight */
static u64 g_cs_lo=~0ull, g_cs_hi;   /* bounds of everything pending/in flight, for a quick reject */
static int g_cs_busy; volatile int g_cs_any; static struct { u32 id, n; } g_cs_incs[64]; static int g_cs_nincs;   /* g_cs_any: anything pending/in flight (gmem_ptr/gmem_read check it) */
static void cs_apply(const u8* tmp, const CsPend* p, int n){
  g_cs_busy=1;
  /* cached vertex/storage buffers on this range are stale */
  g_csgen++; for(int i=0;i<n;i++) for(u64 b=p[i].addr>>16, e=(p[i].addr+p[i].size-1)>>16; b<=e; b++) g_csblk[b&0xFFFF]=g_csgen;
  for(int i=0;i<n;i++){ u8* dst=gmem_ptr(p[i].addr,p[i].size);
    if(dst){ memcpy(dst,tmp+p[i].off,p[i].size); ww_touch((u64)(dst-g_mem)); } else gmem_write(p[i].addr,tmp+p[i].off,p[i].size); }
  g_cs_busy=0; }

static u8* cs_tmp(u32 n){ static u8* tmp; static u32 cap; if(cap<n){ tmp=realloc(tmp,n); cap=n; } return tmp; }

/* wait=0: only if the GPU is already done */
static void cs_complete(int wait){
  if(!g_cs_fl.fence) return;
  GLenum r=p_cws? p_cws(g_cs_fl.fence,GL_SYNC_FLUSH_COMMANDS_BIT,wait? 4000000000ull : 0) : GL_ALREADY_SIGNALED;
  if(r==GL_TIMEOUT_EXPIRED) return;
  if(p_ds) p_ds(g_cs_fl.fence); g_cs_fl.fence=0;
  u8* tmp=cs_tmp(g_cs_fl.used); glBindBuffer(GL_COPY_READ_BUFFER,g_cs_fl.buf); glGetBufferSubData(GL_COPY_READ_BUFFER,0,g_cs_fl.used,tmp);
  cs_apply(tmp,g_cs_fl.p,g_cs_fl.n); g_cs_fl.n=0; g_cs_fl.used=0; g_cs_any= g_cs_npend>0; if(!g_cs_any){ g_cs_lo=~0ull; g_cs_hi=0; }
  /* submits that completed while this was in flight only count as done now; the game waits on them before reading */
  extern void syncpt_incr(u32 id); for(int i=0;i<g_cs_nincs;i++) for(u32 k=0;k<g_cs_incs[i].n;k++) syncpt_incr(g_cs_incs[i].id); g_cs_nincs=0; }

/* syncpoint incrs of a submit get held back (in order) while compute results are in flight */
static void cs_submit_done(u32 id, u32 n){
  extern void syncpt_incr(u32 id);
  if(g_cs_fl.fence && g_cs_nincs>=64){ cs_complete(1);
    /* still full after a timeout: release what is held rather than writing past g_cs_incs */
    if(g_cs_nincs>=64){ for(int i=0;i<g_cs_nincs;i++) for(u32 k=0;k<g_cs_incs[i].n;k++) syncpt_incr(g_cs_incs[i].id); g_cs_nincs=0; } }
  if(g_cs_fl.fence){ g_cs_incs[g_cs_nincs].id=id; g_cs_incs[g_cs_nincs].n=n; g_cs_nincs++; return; }
  for(u32 k=0;k<n;k++) syncpt_incr(id); }

/* an incr inside the stream means everything before it is done, so it has to go after any pending compute results */
void gpu_gl_stream_incr(u32 id){
  extern void syncpt_incr(u32 id);
  if(!t_gpu_thread){ syncpt_incr(id); return; }
  if(g_cs_npend) cs_kick_async();
  cs_submit_done(id,1); }

/* the stream is about to wait on a syncpoint: flush everything in flight */
void gpu_gl_before_syncwait(void){ if(t_gpu_thread && g_cs_fl.fence) cs_complete(1); }

static int cs_inflight(void){ return g_cs_fl.fence!=0; }

/* sync path: land everything pending/in flight in guest memory now */
void cs_flush_pending(void){
  cs_complete(1);
  if(!g_cs_npend){ g_cs_any=0; g_cs_lo=~0ull; g_cs_hi=0; return; }
  glMemoryBarrier(0x00000200 /* GL_BUFFER_UPDATE_BARRIER_BIT */); glBindBuffer(GL_COPY_READ_BUFFER,g_cs_stage);
  u8* tmp=cs_tmp(g_cs_stage_used); glGetBufferSubData(GL_COPY_READ_BUFFER,0,g_cs_stage_used,tmp);
  cs_apply(tmp,(const CsPend*)g_cs_pend,g_cs_npend);
  g_cs_npend=0; g_cs_stage_used=0; g_cs_any=0; g_cs_lo=~0ull; g_cs_hi=0; }

/* end of submit: pending copy goes in flight with a fence */
static void cs_kick_async(void){
  if(!g_cs_npend) return;
  static int sync=-1; if(sync<0) sync=getenv("SWR_CS_SYNC")!=NULL || !p_fs || !p_cws || !p_ds;
  if(sync){ cs_flush_pending(); return; }
  cs_complete(1);   /* one in flight at a time */
  glMemoryBarrier(0x00000200);
  GLuint b=g_cs_fl.buf; u32 c=g_cs_fl.cap;
  g_cs_fl.buf=g_cs_stage; g_cs_fl.cap=g_cs_stage_cap; g_cs_fl.used=g_cs_stage_used; g_cs_fl.n=g_cs_npend; memcpy(g_cs_fl.p,g_cs_pend,sizeof(CsPend)*g_cs_npend);
  g_cs_fl.fence=p_fs(GL_SYNC_GPU_COMMANDS_COMPLETE,0); glFlush();
  g_cs_stage=b; g_cs_stage_cap=c;   /* the other staging buffer (0 = create on next use) */
  g_cs_npend=0; g_cs_stage_used=0; g_cs_any=1; }

/* gmem_ptr/gmem_read on the GPU thread hit memory a compute wrote that hasn't landed yet -> pull it now */
void cs_mem_need(u64 a, u64 n){
  if(a>=g_cs_hi || a+n<=g_cs_lo) return;
  if(g_cs_busy || !t_gpu_thread) return;   /* GL from the GPU thread only */
  int hit=0; for(int i=0;i<g_cs_fl.n && !hit;i++) if(a<g_cs_fl.p[i].addr+g_cs_fl.p[i].size && g_cs_fl.p[i].addr<a+n) hit=1;
  for(int i=0;i<g_cs_npend && !hit;i++) if(a<g_cs_pend[i].addr+g_cs_pend[i].size && g_cs_pend[i].addr<a+n) hit=1;
  if(hit){ u64 t0=plat_ns(); cs_flush_pending(); st_cs_sync++; st_cs_sync_ns+=plat_ns()-t0; } }

static int cs_pending_overlaps(u64 a, u32 n){ for(int i=0;i<g_cs_npend;i++) if(a<g_cs_pend[i].addr+g_cs_pend[i].size && g_cs_pend[i].addr<a+n) return 1; return 0; }

/* newest overlapping result must cover all of [a,a+n) (pending is newer than in flight) */
static int cs_gpu_src(u64 a, u64 n, GLuint* buf, u32* off){
  static int off_=-1; if(off_<0) off_=getenv("SWR_CS_NO_GPUCOPY")!=NULL; if(off_) return 0;
  if(!t_gpu_thread || g_cs_busy || a>=g_cs_hi || a+n<=g_cs_lo || n==0) return 0;
  for(int i=g_cs_npend-1;i>=0;i--){ u64 pa=g_cs_pend[i].addr, pe=pa+g_cs_pend[i].size;
    if(a<pe && pa<a+n){ if(a>=pa && a+n<=pe && g_cs_stage){ *buf=g_cs_stage; *off=g_cs_pend[i].off+(u32)(a-pa); return 1; } return 0; } }
  if(g_cs_fl.fence) for(int i=g_cs_fl.n-1;i>=0;i--){ u64 pa=g_cs_fl.p[i].addr, pe=pa+g_cs_fl.p[i].size;
    if(a<pe && pa<a+n){ if(a>=pa && a+n<=pe && g_cs_fl.buf){ *buf=g_cs_fl.buf; *off=g_cs_fl.p[i].off+(u32)(a-pa); return 1; } return 0; } }
  return 0; }

/* format class for raw SUST.D / SULD.D: 0 f32, 1 f16, 2 unorm8, 3 unorm16 */
static int fmt_cls(GLenum f){ switch(f){ case GL_R16F: case GL_RG16F: case GL_RGBA16F: return 1;
  case GL_R8: case GL_RG8: case GL_RGBA8: case GL_SRGB8_ALPHA8: return 2; case GL_R16: case GL_RG16: case GL_RGBA16: return 3; default: return 0; } }

static GLenum img_fmt(GLenum f){ switch(f){ case GL_SRGB8_ALPHA8: return GL_RGBA8;
  case GL_RGBA32F: case GL_RGBA16F: case GL_RG32F: case GL_RG16F: case GL_R11F_G11F_B10F: case GL_R32F: case GL_R16F: case GL_RGBA32UI: case GL_RGBA16UI:
  case GL_RGB10_A2UI: case GL_RGBA8UI: case GL_RG32UI: case GL_RG16UI: case GL_RG8UI: case GL_R32UI: case GL_R16UI: case GL_R8UI: case GL_RGBA32I: case GL_RGBA16I:
  case GL_RGBA8I: case GL_RG32I: case GL_RG16I: case GL_RG8I: case GL_R32I: case GL_R16I: case GL_R8I: case GL_RGBA16: case GL_RGB10_A2: case GL_RGBA8: case GL_RG16:
  case GL_RG8: case GL_R16: case GL_R8: case GL_RGBA16_SNORM: case GL_RGBA8_SNORM: case GL_RG16_SNORM: case GL_RG8_SNORM: case GL_R16_SNORM: case GL_R8_SNORM: return f;
  default: return 0; } }
typedef struct CsProg { u64 key; GLuint prog; int failed; ShaderInfo si; struct CsProg* next; GLint loc[4]; int loc_ok; } CsProg;
static CsProg* g_csp[256]; static u64 st_cs_run, st_cs_fail;
static u8 g_cs_cb_[8][0x10000]; static u32 g_cs_cbn[8];

static int cs_cb_read(u32 idx, u32 off, u32* out){ if(idx<8 && off+4<=g_cs_cbn[idx]){ memcpy(out,g_cs_cb_[idx]+off,4); return 1; } return 0; }

void gpu_gl_dispatch(GpuChannel* ch, const u32* q, u64 code){
  if(getenv("SWR_NO_COMPUTE")) return;
  extern void r3d_pending_flush(void); r3d_pending_flush();
  u32* rc=ch->rcomp; u64 prog=code+q[8];
  u32 gx=q[12]&0x7FFFFFFF, gy=q[13]&0xFFFF, gz=q[13]>>16, lx=q[18]>>16, ly=q[19]&0xFFFF, lz=q[19]>>16, shm=q[17]&0x3FFFF;
  if(!gx || !gy || !gz || !lx || !ly || !lz) return;
  /* cbufs from the QMD */
  u64 cba[8]={0}; u32 cbs[8]={0};
  for(int i=0;i<8;i++) if((q[20]>>i)&1){ cba[i]=((u64)(q[30+2*i]&0xFF)<<32)|q[29+2*i]; u32 sz=(q[30+2*i]>>15)&0x1FFFF; if(!sz || sz>0x10000) sz=0x10000; cbs[i]=sz;
    g_cs_cbn[i]=sz; gmem_read(cba[i],g_cs_cb_[i],sz); } else g_cs_cbn[i]=0;
  static u8 buf[0x10000+80];
  memset(buf,0,80); gmem_read(prog,buf+80,0x10000);
  u64 key=fast_hash(buf+80,0x4000,0)^((u64)lx<<40)^((u64)ly<<48)^((u64)lz<<56)^((u64)shm<<20);
  CsProg* p=g_csp[key&255]; while(p && p->key!=key) p=p->next;
  if(!p){ p=calloc(1,sizeof *p); p->key=key; p->next=g_csp[key&255]; g_csp[key&255]=p;
    memset(&p->si,0,sizeof p->si); p->si.cs_local[0]=lx; p->si.cs_local[1]=ly; p->si.cs_local[2]=lz; p->si.shared_size=(int)shm;
    int (*old)(u32,u32,u32*)=g_shader_cb_read; g_shader_cb_read=cs_cb_read;
    char* src=shader_to_glsl(buf,sizeof buf,ST_CS,&p->si); g_shader_cb_read=old;
    if(!src || p->si.unsupported){ p->failed=1; LOG("compute %016llx: not translated (%d instructions, first %s)\n",(unsigned long long)key,p->si.unsupported,p->si.first_unsupported); }
    else { char err[4096]; GLuint sh=compile(GL_COMPUTE_SHADER,src,err,sizeof err);
      if(!sh){ p->failed=1; LOG("compute %016llx failed to compile: %.600s\n",(unsigned long long)key,err); }
      else { GLuint pr=glCreateProgram(); glAttachShader(pr,sh); glLinkProgram(pr); GLint ok=0; glGetProgramiv(pr,GL_LINK_STATUS,&ok); glDeleteShader(sh);
        if(!ok){ glGetProgramInfoLog(pr,sizeof err,NULL,err); LOG("compute %016llx failed to link: %.600s\n",(unsigned long long)key,err); glDeleteProgram(pr); p->failed=1; }
        else { p->prog=pr; static int said; if(said<12){ said++; LOG("compute %016llx ready: block %ux%ux%u, %d global buffers, %d textures\n",(unsigned long long)key,lx,ly,lz,p->si.ngbuf,p->si.ntex); } } } }
    if(src && getenv("SWR_DUMP_SHADERS")){ char pth[128]; snprintf(pth,sizeof pth,"shader_%016llx_cs.glsl",(unsigned long long)key); FILE* f=fopen(pth,"w"); if(f){ fputs(src,f); fclose(f); } }
    free(src); }
  if(p->failed || !p->prog){ st_cs_fail++; trace_note("COMPUTE %016llx (not translated)\n",(unsigned long long)key); return; }
  glUseProgram(p->prog); g_pipe_on=0;
  /* cbufs at binding 36+i (translator's 'other stages' range) */
  static GLuint ub[8]; for(int i=0;i<8;i++) if(p->si.cbuf_mask&(1u<<i)){ if(!ub[i]) glGenBuffers(1,&ub[i]);
      glBindBuffer(GL_UNIFORM_BUFFER,ub[i]); static u8 z[0x10000]; u32 n=g_cs_cbn[i];
      if(n){ if(n<0x10000){ memcpy(z,g_cs_cb_[i],n); memset(z+n,0,0x10000-n); glBufferData(GL_UNIFORM_BUFFER,0x10000,z,GL_STREAM_DRAW); } else glBufferData(GL_UNIFORM_BUFFER,0x10000,g_cs_cb_[i],GL_STREAM_DRAW); }
      else { memset(z,0,sizeof z); glBufferData(GL_UNIFORM_BUFFER,0x10000,z,GL_STREAM_DRAW); }
      glBindBufferRange(GL_UNIFORM_BUFFER,36+i,ub[i],0,0x10000); g_ub_bound[36+i]=0; }
  /* texture handles come from bank tex_cb_index (0x982) of the compute engine */
  GLint tcls[32]={0}, tbpp[32]={0}, icls[8]={0}, ibpp[8]={0}; int nimg_ok=0;
  { u64 tic_base=((u64)rc[0x55D]<<32)|rc[0x55E], tsc_base=((u64)rc[0x557]<<32)|rc[0x558]; u32 tcb=rc[0x982]&7;
    for(int i=0;i<p->si.ntex && i<32;i++){ ShTex* st=&p->si.tex[i]; u32 cb= st->bindless? (st->bl_cbuf&7) : tcb; u32 h=0; cs_cb_read(cb,st->cbuf_off*4,&h);
      if(st->bindless && st->bl2){ u32 h2=0; cs_cb_read(st->bl2_cbuf&7,st->bl2_off*4,&h2); h|=h2; }
      u32 tic[8], tsc[8]; gmem_read(tic_base+(h&0xFFFFF)*32ull,tic,32); gmem_read(tsc_base+((h>>20)&0xFFF)*32ull,tsc,32);
      GLenum want= st->type==2? GL_TEXTURE_3D : st->type==3? (st->array? GL_TEXTURE_CUBE_MAP_ARRAY : GL_TEXTURE_CUBE_MAP) : st->array? GL_TEXTURE_2D_ARRAY : GL_TEXTURE_2D;
      Tex* t=tex_from_tic(tic); GLuint id= t && t->target==want? t->id : (t && tex_view(t,want)? t->view : null_tex(want));
      glActiveTexture(GL_TEXTURE0+64+i); glBindTexture(want,id); glBindSampler(64+i,sampler_get(tsc));
      tcls[i]= t? fmt_cls(t->f.ifmt) : 0; tbpp[i]= t && t->f.bpp? (int)t->f.bpp : 4; }
    /* SUST targets */
    for(int i=0;i<p->si.nimg && i<8;i++){ u32 cb= p->si.img[i].bindless? (p->si.img[i].bl_cbuf&7) : tcb; u32 h=0; cs_cb_read(cb,p->si.img[i].cbuf_off*4,&h);
      u32 tic[8]; gmem_read(tic_base+(h&0xFFFFF)*32ull,tic,32); Tex* t=tex_from_tic(tic); GLenum f= t? img_fmt(t->f.ifmt) : 0;
      icls[i]= t? fmt_cls(t->f.ifmt) : 0; ibpp[i]= t && t->f.bpp? (int)t->f.bpp : 4;
      if(t && f){ int ty=p->si.img[i].type; glBindImageTexture(i,t->id,0,(ty==2||ty==4||ty==5)? GL_TRUE : GL_FALSE,0,GL_WRITE_ONLY,f); t->gpu_written=1; t->wgen++; nimg_ok++;
        static int said; if(said<8){ said++; LOG("compute: writes image %ux%ux%u at %llx (format %x)\n",t->w,t->h,t->d,(unsigned long long)t->gva,f); } }
      else { glBindImageTexture(i,0,0,GL_FALSE,0,GL_WRITE_ONLY,GL_R32F); static int said; if(said<4){ said++; LOG("compute: image %d without a usable texture (tic %x)\n",i,h); } } }
    { /* cache uniform locations per program; a glGet per dispatch stalls mesa_glthread */
      if(!p->loc_ok){ p->loc[0]=glGetUniformLocation(p->prog,"swr_ic"); p->loc[1]=glGetUniformLocation(p->prog,"swr_ib"); p->loc[2]=glGetUniformLocation(p->prog,"swr_tc"); p->loc[3]=glGetUniformLocation(p->prog,"swr_tb"); p->loc_ok=1; }
      if(p->loc[0]>=0) glUniform1iv(p->loc[0],8,icls); if(p->loc[1]>=0) glUniform1iv(p->loc[1],8,ibpp);
      if(p->loc[2]>=0) glUniform1iv(p->loc[2],32,tcls); if(p->loc[3]>=0) glUniform1iv(p->loc[3],32,tbpp); }
    mb_reset(); }
  /* ssbos */
  static GLuint sb[16]; u64 sa[16]; u32 ss[16];
  for(int i=0;i<p->si.ngbuf && i<16;i++){ if(!sb[i]) glGenBuffers(1,&sb[i]);
    u32 v[3]={0,0,0}, gb=p->si.gbuf_cbuf_idx[i]; cs_cb_read(gb,p->si.gbuf_cbuf_off[i],&v[0]); cs_cb_read(gb,p->si.gbuf_cbuf_off[i]+4,&v[1]); cs_cb_read(gb,p->si.gbuf_cbuf_off[i]+8,&v[2]);
    sa[i]=((u64)v[1]<<32)|v[0]; ss[i]= p->si.gbuf_sized[i]? v[2] : 0;
    if(sa[i] && !p->si.gbuf_sized[i]){ extern u64 gmmu_run(u64,u64,u64*); u64 cpu=0; u64 run=gmmu_run(sa[i],1u<<20,&cpu); ss[i]= run>16? (u32)run : 16; }
    if(!ss[i]) ss[i]=16; if(ss[i]>(16u<<20)) ss[i]=16u<<20; ss[i]=(ss[i]+3)&~3u;
    { GLuint gsb; u32 gso; if(sa[i] && g_cs_any && cs_gpu_src(sa[i],ss[i],&gsb,&gso)){
        glBindBuffer(GL_COPY_WRITE_BUFFER,sb[i]); glBufferData(GL_COPY_WRITE_BUFFER,ss[i],NULL,GL_DYNAMIC_COPY);
        glBindBuffer(GL_COPY_READ_BUFFER,gsb); glCopyBufferSubData(GL_COPY_READ_BUFFER,GL_COPY_WRITE_BUFFER,gso,0,ss[i]);
        glBindBufferBase(GL_SHADER_STORAGE_BUFFER,i,sb[i]); st_cs_gpucopy++; continue; } }
    if(sa[i] && cs_pending_overlaps(sa[i],ss[i])){ u64 t0=plat_ns(); cs_flush_pending(); st_cs_sync++; st_cs_sync_ns+=plat_ns()-t0; }
    static u8* tmp; static u32 cap; if(cap<ss[i]){ tmp=realloc(tmp,ss[i]); cap=ss[i]; }
    if(sa[i]) gmem_read(sa[i],tmp,ss[i]); else memset(tmp,0,ss[i]);
    glBindBuffer(GL_SHADER_STORAGE_BUFFER,sb[i]); glBufferData(GL_SHADER_STORAGE_BUFFER,ss[i],tmp,GL_DYNAMIC_COPY); glBindBufferBase(GL_SHADER_STORAGE_BUFFER,i,sb[i]); }
  glDispatchCompute(gx,gy,gz); st_cs_run++;
  if(nimg_ok) glMemoryBarrier(0x20|0x08|0x100|0x400|0x80);   /* images -> textures, copies, fbos */
  trace_note("COMPUTE %016llx grid %ux%ux%u block %ux%ux%u buffers %d (writes %x)\n",(unsigned long long)key,gx,gy,gz,lx,ly,lz,p->si.ngbuf,p->si.gbuf_wmask);
  if(p->si.gbuf_wmask){ glMemoryBarrier(0x00000200|0x00002000 /* BUFFER_UPDATE | SHADER_STORAGE */);
    for(int i=0;i<p->si.ngbuf && i<16;i++) if(((p->si.gbuf_wmask>>i)&1) && sa[i]){
      if(g_cs_npend>=256 || g_cs_stage_used+ss[i]>(32u<<20)) cs_flush_pending();
      u32 need=g_cs_stage_used+ss[i];
      if(!g_cs_stage || need>g_cs_stage_cap){ /* growing: read back what's pending first */
        cs_flush_pending(); u32 nc=g_cs_stage_cap? g_cs_stage_cap*2 : (1u<<20); while(nc<ss[i]) nc*=2;
        if(!g_cs_stage) glGenBuffers(1,&g_cs_stage); glBindBuffer(GL_COPY_WRITE_BUFFER,g_cs_stage); glBufferData(GL_COPY_WRITE_BUFFER,nc,NULL,GL_DYNAMIC_READ); g_cs_stage_cap=nc; }
      glBindBuffer(GL_COPY_READ_BUFFER,sb[i]); glBindBuffer(GL_COPY_WRITE_BUFFER,g_cs_stage);
      glCopyBufferSubData(GL_COPY_READ_BUFFER,GL_COPY_WRITE_BUFFER,0,g_cs_stage_used,ss[i]);
      g_cs_pend[g_cs_npend].addr=sa[i]; g_cs_pend[g_cs_npend].off=g_cs_stage_used; g_cs_pend[g_cs_npend].size=ss[i]; g_cs_npend++; g_cs_any=1;
      if(sa[i]<g_cs_lo) g_cs_lo=sa[i]; if(sa[i]+ss[i]>g_cs_hi) g_cs_hi=sa[i]+ss[i];
      g_cs_stage_used=(g_cs_stage_used+ss[i]+255)&~255u; }
    /* fresh SSBOs for the next dispatch so it doesn't wait on these */
    for(int i=0;i<p->si.ngbuf && i<16;i++) if((p->si.gbuf_wmask>>i)&1){ glDeleteBuffers(1,&sb[i]); sb[i]=0; } }
  glUseProgram(0); state_dirty(); }
