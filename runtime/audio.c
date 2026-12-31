/* SwitchRecomp - Copyright 2026 MZ Labs
   Licensed under the Apache License 2.0. See LICENSE.txt and NOTICE.txt;
   any copy or derived work must keep the credit to SwitchRecomp by MZ Labs. */
/* AudioRenderer sample playback. Wire offsets follow the audren service ABI.
   Decoding and mixing run on the guest audio update thread; waveOut owns a
   bounded set of copied PCM buffers, never pointers into guest memory. */
#include "rt.h"
#include <math.h>
#ifdef _WIN32
#include <mmsystem.h>
#elif !defined(__ANDROID__)
#include <dlfcn.h>   /* SDL2 audio, loaded at run time */
#endif
#define AF 240
#define AC 6
#define AM 64
#define AR 1024
#define AV 4096
static u32 au32(const u8*p){u32 v;memcpy(&v,p,4);return v;}
static i32 ai32(const u8*p){i32 v;memcpy(&v,p,4);return v;}
static u64 au64(const u8*p){u64 v;memcpy(&v,p,8);return v;}
static float af32(const u8*p){float v;memcpy(&v,p,4);return isfinite(v)?v:0;}
static i16 as16(const u8*p){i16 v;memcpy(&v,p,2);return v;}
static int avalid(u64 addr,u64 bytes){
  if(!addr || !bytes || addr>=AS_SIZE || bytes>AS_SIZE-addr)return 0;
  while(bytes){MemBlock b;mem_query(addr,&b);if(!(b.perm&PERM_R)||!b.size||addr<b.addr||addr-b.addr>=b.size)return 0;
    u64 n=b.size-(addr-b.addr);if(n>bytes)n=bytes;addr+=n;bytes-=n;}return 1;
}
typedef struct {float *pcm;u32 frames;u8 channels,loop,slot,eos;} ABuffer;
typedef struct {
  ABuffer q[8];int nq;double position,played_fraction;u64 played;u32 consumed;
  u8 submitted[4],was_playing,format_warned; i16 h1[AC],h2[AC];
  float filter[AC][2][4];
  u8 playing, starved; double step; u32 park_t; u8 fade_n, stopping; float vol_prev;   /* build 32: park tick, stop-fade bookkeeping; build 33: last applied volume, the envelope start */
} AVoice;
typedef struct {u8 valid,used;u32 count,dest;float volume,matrix[24][24];} AMix;
/* I3DL2 reverb (effect type 5). A game can run one in place on buffers of its submix with a low dry gain: without it that
   whole send bus plays dry and loud (4x, +12 dB, at a dry gain of 0.25) and with no room sound.
   Own implementation of the I3DL2 model: room/HF input gain, a pre-delay with early-reflection taps, two diffusion
   all-passes and a 4-line feedback delay network with HF damping for the late reverb */
#define RV_PRE 32768
#define RV_LINE 4096
#define RV_AP 1024
typedef struct {
  float pre[RV_PRE],line[4][RV_LINE],ap[2][RV_AP],lp[4],inlp;u32 pos;
  u8 key[0x48];float room,hf,inlp_c,refl,rev,dry,diff,g[4],damp[4];u32 refl_d,rev_d,len[4],ap_len[2];
} AReverb;
/* build 28: audren effect types 3 (Delay) and 6 (BiquadFilter), modelled from the Ryujinx/Ryubing
   reference (git.ryujinx.app/projects/Ryubing, src/Ryujinx.Audio/Renderer, read 2026-12-25):
   DelayParameter/BiquadFilterEffectParameter2 layouts, DelayState/DelayLine/ProcessBiquadFilter
   equations, Q14 fixed-point gains, the x64//64 headroom scaling, ProcessingOrder execution order.
   EffectType enum (EffectType.cs): BufferMix=1 AuxiliaryBuffer=2 Delay=3 Reverb=4 Reverb3d=5
   BiquadFilter=6 Limiter=7 CaptureBuffer=8 Compressor=9.
   Kill switches: SWR_NO_EFFECT_DELAY=1 / SWR_NO_EFFECT_BIQ=1 */
typedef struct { float* buf; u32 cur, last, cap; } ADLine;
typedef struct {
  ADLine ln[6]; float z[6]; float m[6][6];
  float ing, fbg, outg, dryg, spread, lpamt, fbraw;
  u16 ch, chmax, dmax, dtime; u32 rate; u8 inited, mono;
} ADelaySt;
typedef struct { float s0[6], s1[6]; } ABiqSt;
static float q14(u32 v){ return (float)(i32)v / 16384.0f; }
static void adline_free(ADLine*l){ if(l->buf){ free(l->buf); l->buf=NULL; } l->cur=l->last=l->cap=0; }
static int adline_alloc(ADLine*l, u32 n){   /* n = SampleCountMax+1, as DelayLine's ctor */
  if(l->buf && l->cap==n) return 1;
  adline_free(l); l->buf=calloc(n,sizeof(float)); if(!l->buf) return 0; l->cap=n; return 1; }
static float adline_read(ADLine*l){ return l->buf[l->cur]; }
static void adline_update(ADLine*l, float v){ l->buf[l->cur++]=v; if(l->cur>=l->last) l->cur=0; }
typedef struct {u8 type,enabled,is_new;u8 rvlog;u32 mix;u32 order;u64 phash;u8 param[0xA0];AReverb*rv;ADelaySt*dly;ABiqSt*biq;} AEffect;   /* build 31: rvlog = the type-5 reverb activation line was printed for this slot */
#define AE 32
/* Splitters: a voice whose mix id is "none" sends each of its channels to the splitter's destinations instead,
   channel c to destinations c, c+channels, c+2*channels... Each destination names a mix and a volume per buffer of
   it. Metroid Prime 4 routes every playing voice this way (5 splitters, 141 destinations in use); without them the
   voices went straight into the final mix with their direct-mix gains (zero for these), skipping the submixes and
   their reverb: most sounds were missing and the rest came out far too quiet. Updates carry only what changed, so
   the state is kept here. Wire layout (REV15): header 0x20 ('SNDH', info count, destination count), then infos
   ('SNDI', id, sample rate, count, destination ids; 0x1C+4*count bytes), then 0xA8-byte destinations ('SNDD', id,
   24 volumes at 8, mix id at 0x68, in use at 0x9C) */
#define ASI 256
#define ASD 1024
#define ASL 96
typedef struct {u32 count;u16 ids[ASL];} ASplit;
typedef struct {u32 mix;u8 used;float volume[24];} ADest;
typedef struct {
  AVoice *voices;AMix mix[AM];u8 resources[AR][0x70];u8 resource_valid[AR];
  float *samples;u8 sink_inputs[AC];u32 sink_count;u64 ticks;int logged_voice,logged_routes;
  float downmix[4];AEffect effect[AE];u32 effect_count;
  ASplit split[ASI];ADest dest[ASD];
} ARenderer;
static void atrace_voice(const char*event,u32 id,AVoice*v,const u8*vi,const u8*wb){
  static int checked;static FILE*f;if(!checked){checked=1;const char*p=getenv("SWR_AUDIO_VOICE_CSV");if(p&&*p){f=fopen(p,"w");if(f)fprintf(f,"ns,event,id,played,consumed,queued,state,rate,format,address,bytes,start,end,loop,eos,context,context_bytes,first16\n");}}
  if(!f)return;
  char hex[33]={0};u64 addr=wb?au64(wb):0,bytes=wb?au64(wb+8):0;
  if(wb&&bytes>=16&&avalid(addr,16))for(int k=0;k<16;k++)sprintf(hex+k*2,"%02x",((u8*)GP(addr))[k]);
  fprintf(f,"%llu,%s,%u,%llu,%u,%d,%u,%u,%u,%llx,%llu,%d,%d,%u,%u,%llx,%llu,%s\n",(unsigned long long)plat_ns(),event,id,(unsigned long long)v->played,v->consumed,v->nq,vi[0xA],au32(vi+0xC),vi[0xB],(unsigned long long)addr,(unsigned long long)bytes,wb?ai32(wb+0x10):0,wb?ai32(wb+0x14):0,wb?wb[0x18]:0,wb?wb[0x19]:0,(unsigned long long)(wb?au64(wb+0x20):0),(unsigned long long)(wb?au64(wb+0x28):0),hex);fflush(f);
}
static void apop(AVoice*v){if(!v->nq)return;free(v->q[0].pcm);memmove(v->q,v->q+1,(v->nq-1)*sizeof(v->q[0]));v->nq--;v->consumed++;}
static void aclear(AVoice*v,int reset){while(v->nq)apop(v);v->position=0;v->played_fraction=0;if(reset)v->played=0;}
/* DSP ADPCM: each 8-byte frame has one predictor/scale byte and 14 signed
   four-bit samples. Coefficients are signed Q11; histories are saturated PCM16. */
static i16 adpcm_sample(const u8*data,u32 sample,const i16*coef,i16*h1,i16*h2){
  u32 block=sample/14,sub=sample%14;u8 header=data[block*8];u32 predictor=header>>4;
  if(predictor>=8)return 0;
  u8 packed=data[block*8+1+sub/2];int nibble=(sub&1)?packed&15:packed>>4;if(nibble>=8)nibble-=16;
  i64 value=((i64)nibble*(1u<<(header&15))*2048+(i64)coef[predictor*2]*(*h1)+(i64)coef[predictor*2+1]*(*h2)+1024)>>11;
  if(value>32767)value=32767;if(value< -32768)value= -32768;*h2=*h1;*h1=(i16)value;return (i16)value;
}
static ABuffer adecode(AVoice*v,const u8*vi,const u8*wb,int slot){
  ABuffer b={0};u64 address=au64(wb),size=au64(wb+8);i32 start=ai32(wb+0x10),end=ai32(wb+0x14);
  u32 channels=au32(vi+0x18),format=vi[0xB];
  if(start<0||end<=start||end>8000000||!channels||channels>AC||!avalid(address,size))return b;
  u32 bytes=format==1?1:format==2?2:format==3?3:format==4||format==5?4:0;
  if(format==6){if(channels!=1||(u64)((end+13)/14)*8>size)return b;}
  else if(!bytes||(u64)end*channels*bytes>size)return b;
  b.frames=(u32)(end-start);b.channels=(u8)channels;b.loop=wb[0x18];b.eos=wb[0x19];b.slot=(u8)slot;
  b.pcm=malloc((size_t)b.frames*channels*sizeof(float));if(!b.pcm){b.frames=0;return b;}
  const u8*data=GP(address);
  if(format==6){i16 coef[16]={0};u64 ep=au64(vi+0x48),esz=au64(vi+0x50);
    if(esz<32||!avalid(ep,32)){free(b.pcm);b.pcm=NULL;b.frames=0;return b;}memcpy(coef,GP(ep),32);
    i16 h1=v->h1[0],h2=v->h2[0];u64 context=au64(wb+0x20),context_size=au64(wb+0x28);
    if(context_size>=6&&avalid(context,6)){h1=as16(GP(context)+2);h2=as16(GP(context)+4);}
    for(i32 n=0;n<end;n++){i16 sample=adpcm_sample(data,(u32)n,coef,&h1,&h2);if(n>=start)b.pcm[n-start]=sample/32768.0f;}
    v->h1[0]=h1;v->h2[0]=h2;
  }else for(u32 n=0;n<b.frames;n++)for(u32 ch=0;ch<channels;ch++){
    const u8*p=data+((size_t)n+start)*channels*bytes+ch*bytes;float sample=0;
    if(format==1)sample=(i8)*p/128.0f;
    else if(format==2)sample=as16(p)/32768.0f;
    else if(format==3){i32 a=(i32)((u32)p[0]|((u32)p[1]<<8)|((u32)p[2]<<16));if(a&0x800000)a-=0x1000000;sample=a/8388608.0f;}
    else if(format==4)sample=(float)(ai32(p)/2147483648.0);
    else if(format==5)sample=af32(p);
    b.pcm[n*channels+ch]=sample;
  }
  return b;
}
static void abiquad_trace(const u8*p){   /* SWR_AUDIO_BIQUAD_TRACE=1: each distinct coefficient set once, with its DC gain both ways */
  static int on=-1;static u64 seen[64];static int nseen;if(on<0)on=getenv("SWR_AUDIO_BIQUAD_TRACE")!=NULL;if(!on||nseen>=64)return;
  u64 key=0;memcpy(&key,p+2,8);key^=(u64)as16(p+10)<<48;for(int i=0;i<nseen;i++)if(seen[i]==key)return;seen[nseen++]=key;
  float b0=as16(p+2)/16384.f,b1=as16(p+4)/16384.f,b2=as16(p+6)/16384.f,a1=as16(p+8)/16384.f,a2=as16(p+10)/16384.f;
  LOG("audio biquad: b %.4f %.4f %.4f  a %.4f %.4f  DC gain %.3f (feedback added)\n",b0,b1,b2,a1,a2,(b0+b1+b2)/(1-a1-a2));}
static float abiquad(AVoice*v,const u8*vi,u32 channel,float value){
  for(int k=0;k<2;k++){const u8*p=vi+0x24+k*12;if(!p[0])continue;float*h=v->filter[channel][k];abiquad_trace(p);
    /* the audio renderer stores the feedback coefficients already negated: y = b0 x + b1 x1 + b2 x2 + a1 y1 + a2 y2
       (as Ryujinx's BiquadFilterHelper runs it). Subtracting them turned the game's underwater low-pass unstable:
       the output overflowed, the guard below zeroed it, and Samus was silent underwater instead of muffled */
    float y=(as16(p+2)*value+as16(p+4)*h[0]+as16(p+6)*h[1]+as16(p+8)*h[2]+as16(p+10)*h[3])/16384.0f;
    if(!isfinite(y))y=0;h[1]=h[0];h[0]=value;h[3]=h[2];h[2]=y;value=y;}return value;
}
#ifndef SWR_AUDIO_TEST
static void aoutput(const i16*pcm){
#ifdef _WIN32
  enum {NB=32};static HWAVEOUT device;static WAVEHDR headers[NB];static i16 samples[NB][AF*2];static u8 busy[NB];
  static int attempted;static u64 writes,dropped;static SRWLOCK lock=SRWLOCK_INIT;
  static int trace_checked;static FILE*trace;static u64 previous_ns;
  if(!trace_checked){trace_checked=1;const char*path=getenv("SWR_TEST_AUDIO_STATS");if(path&&*path){trace=fopen(path,"w");if(trace)fprintf(trace,"ns,guest_frame,dt_ms,writes,drops,queued,clipped,silent,potential_empty\n");}}
  AcquireSRWLockExclusive(&lock);
  if(!attempted){attempted=1;if(!getenv("SWR_MUTE_AUDIO")){
    WAVEFORMATEX format={0};format.wFormatTag=WAVE_FORMAT_PCM;format.nChannels=2;format.nSamplesPerSec=48000;format.wBitsPerSample=16;format.nBlockAlign=4;format.nAvgBytesPerSec=192000;
    MMRESULT result=waveOutOpen(&device,WAVE_MAPPER,&format,0,0,CALLBACK_NULL);
    if(result!=MMSYSERR_NOERROR){device=NULL;WARN("audio: waveOutOpen failed (%u)\n",result);}
    else{for(int k=0;k<NB;k++){headers[k].lpData=(LPSTR)samples[k];headers[k].dwBufferLength=sizeof samples[k];waveOutPrepareHeader(device,&headers[k],sizeof(WAVEHDR));}
      LOG("audio: Windows output opened, stereo PCM16 at 48000 Hz\n");}}}
  if(device){int slot=-1,queued=0;for(int k=0;k<NB;k++){if(busy[k]&&(headers[k].dwFlags&WHDR_DONE))busy[k]=0;if(!busy[k]&&slot<0)slot=k;if(busy[k])queued++;}
    int potential_empty=queued==0&&writes>0;
    if(slot>=0){memcpy(samples[slot],pcm,sizeof samples[slot]);MMRESULT result=waveOutWrite(device,&headers[slot],sizeof(WAVEHDR));if(result==MMSYSERR_NOERROR){busy[slot]=1;writes++;}else WARN("audio: waveOutWrite failed (%u)\n",result);}else dropped++;
    if(trace){u64 now=plat_ns();u32 clipped=0,silent=0;for(u32 n=0;n<AF*2;n++){if(pcm[n]==32767||pcm[n]==-32768)clipped++;if(pcm[n]==0)silent++;}
      fprintf(trace,"%llu,%d,%.6f,%llu,%llu,%d,%u,%u,%d\n",(unsigned long long)now,g_frames,previous_ns?(now-previous_ns)/1e6:0,(unsigned long long)writes,(unsigned long long)dropped,queued,clipped,silent,potential_empty);previous_ns=now;if(writes%200==0)fflush(trace);}
    if(writes&&writes%2000==0)LOG("audio: %llu chunks queued, %llu overflow drops\n",(unsigned long long)writes,(unsigned long long)dropped);
  }
  ReleaseSRWLockExclusive(&lock);
#elif !defined(__ANDROID__)
  /* Linux / Steam Deck: SDL2's queued audio (PipeWire, PulseAudio or ALSA, whichever the system has), loaded at run
     time like the controllers (backend_x11.c). Same format and the same cap as the Windows path: 32 chunks of
     5 ms queued at most, a chunk past that is dropped rather than letting latency grow */
  typedef struct { int freq; u16 format; u8 channels, silence; u16 samples, padding; u32 size; void* callback; void* userdata; } SdlSpec;
  static int attempted; static u32 dev; static u64 writes, dropped, dry;   /* dry: the device had played everything (an audible gap) */
  static int (*init_sub)(u32); static u32 (*open_dev)(const char*,int,const SdlSpec*,SdlSpec*,int);
  static void (*pause_dev)(u32,int); static int (*queue)(u32,const void*,u32); static u32 (*queued)(u32);
  if(!attempted){ attempted=1;
    if(!getenv("SWR_MUTE_AUDIO")){
      void* h=dlopen("libSDL2-2.0.so.0",RTLD_NOW|RTLD_LOCAL); if(!h) h=dlopen("libSDL2.so",RTLD_NOW|RTLD_LOCAL);
      if(h){ *(void**)&init_sub=dlsym(h,"SDL_InitSubSystem"); *(void**)&open_dev=dlsym(h,"SDL_OpenAudioDevice"); *(void**)&pause_dev=dlsym(h,"SDL_PauseAudioDevice");
        *(void**)&queue=dlsym(h,"SDL_QueueAudio"); *(void**)&queued=dlsym(h,"SDL_GetQueuedAudioSize"); }
      if(init_sub && open_dev && pause_dev && queue && queued && init_sub(0x10)==0){   /* SDL_INIT_AUDIO */
        SdlSpec want={48000,0x8010,2,0,AF,0,0,NULL,NULL}, have;   /* AUDIO_S16LSB, stereo, one chunk per period */
        memset(&have,0,sizeof have);
        dev=open_dev(NULL,0,&want,&have,0);
        if(dev){ pause_dev(dev,0); LOG("audio: SDL2 output opened, stereo PCM16 at 48000 Hz\n"); }
        else WARN("audio: SDL2 could not open an output device\n"); }
      else WARN("audio: no sound (libSDL2-2.0.so.0 not found or its audio failed to start)\n"); } }
  if(dev){
    /* the game hands over 5 ms at a time, as fast as it plays: with nothing queued ahead, any delay on the game's audio
       thread left the device empty (1949 of 2000 chunks in the intro found the queue empty: crackle and gaps). Keep a
       cushion: 20 ms of silence in front whenever the queue has run empty, then it stays about that deep */
    u32 q=queued(dev); if(writes>50 && q==0) dry++;
    if(q==0){ static const short silence[AF*2]; for(int k=0;k<4;k++) queue(dev,silence,AF*4); q=4u*AF*4u; }
    if(q < 32u*AF*4u){ if(queue(dev,pcm,AF*4)==0) writes++; } else dropped++;
    if(writes && writes%2000==0) LOG("audio: %llu chunks queued, %llu overflow drops, %llu underruns (the output ran dry)\n",(unsigned long long)writes,(unsigned long long)dropped,(unsigned long long)dry); }
#else
  (void)pcm;
#endif
}
#else
static void aoutput(const i16*pcm);
#endif
static u64 g_voice_clamped;   /* build 26: voices whose volume was held down at 1.0 */
static float g_audio_side[2];   /* loudest left and right sample since the last audio log line */
/* build 35: the in-game per-bus sliders. Alex's report (2026-12-19): only the global slider does anything; the
   per-channel/per-bus sliders are dead. The renderer input carries the bus gains (SNDD dest volumes, AMix mix
   volumes) and aroutes() applies them every update, so either the game never changes them in the input stream
   (the slider writes somewhere else) or it changes them and we miss the delta. These arrays remember the last
   applied value of every bus gain; a change is logged once ("bus gain"), so the next session NAMES where the
   slider values land, or proves the input stream never carries them. SWR_NO_BUS_LOG=1: silent */
static float g_bus_last[ASD+AM*24+1];   /* [0..ASD) dest volumes flattened below, then per-mix */
static u8 g_bus_have[ASD+AM*24+1];
static float g_win_peak;        /* build 34: loudest sample over the WHOLE window; the old 'peak' was the last tick's, mislabeled */
static u64 g_audio_starved, g_audio_clipped, g_audio_gaps;   /* reported with the "active voices" line */
/* How many more 5 ms blocks every playing voice can still mix from what it has queued (looping sounds don't count).
   main.c mixes no more than this when catching up after a late update: a voice that ran dry mid-block was cut off
   (an audible click), and the game would have queued more on its next update. SWR_AUDIO_HEADROOM=0: mix them all */
u32 audio_headroom(SvcObj* o){
  ARenderer* r=(ARenderer*)(size_t)o->u[4]; if(!r) return 1000;
  double best=1e9;
  for(u32 id=0;id<AV;id++){ AVoice* v=&r->voices[id]; if(!v->playing || !v->nq || v->q[v->nq-1].loop) continue;
    double rem=-v->position; for(int k=0;k<v->nq;k++) rem+=v->q[k].frames;
    double st= v->step>0? v->step : 1.0; double blocks=rem/st/AF; if(blocks<best) best=blocks; }
  return best>=1000? 1000 : best<0? 0 : (u32)best; }
/* Metroid Prime 4 parks voices at state 2 while it handles input: still in use, still playing, buffers queued, and
   the same voices resume with the same rate and no resubmission one update later. The gate below took only play 0
   and the stop rule cleared only play 1, so a parked voice matched neither: not mixed, not stopped, silent with its
   queue intact, and the mix fell to its reverb tail for the length of the park, 5 to 65 ms per press. Keep a state-2
   voice feeding its queue; a real stop (play 1) still clears. SWR_AUDIO_PLAY2=0: the old gate */
static int g_play2_hold(void){ static int c=-1; if(c<0){ const char*e=getenv("SWR_AUDIO_PLAY2"); c=e&&e[0]?(atoi(e)!=0):1; } return c; }
/* On the same input the game re-bases every voice's volume to about a sixth of the level it was already at, for one
   5 ms chunk, then climbs back in sixths. That first step is five sixths of the amplitude in a single sample: a pop,
   and the climb is the quiet moment that follows it. Two 10-minute console captures carry 1 to 3 of these ladders in
   20 minutes of gameplay against one per press here, so the console does not render them. Hold the established level
   across a detected re-base: an ask below 55% of the level this voice was at holds it until the ask returns or 120 ms
   pass, whichever comes first. A voice still climbing into a sound never holds, and a collapse to silence is left
   alone. SWR_AUDIO_RAMP_HOLD=0: the game's own volume, unheld */
static u32 g_hot_tick; static int g_ramp_hold_on(void){ static int c=-1; if(c<0){ const char*e=getenv("SWR_AUDIO_RAMP_HOLD"); c=e&&e[0]?(atoi(e)!=0):1; } return c; }
/* Build 24: the pop-ladder gate. The ladder re-bases to about a sixth (16.7%); a 30% gate still catches it
   while letting gradual near-wall attenuation (occlusion, typically a move that stays above ~30% of the
   level) through unheld. The old 55% gate held real attenuation and flickered it against the new level.
   SWR_RAMP_GATE=0.55: the old gate exactly. */
static float g_ramp_gate(void){ static float c=-1; if(c<0){ const char*e=getenv("SWR_RAMP_GATE"); c=e&&e[0]?(float)atof(e):0.30f; } return c; }
static float ramp_est_[AV], ramp_hold_[AV]; static int ramp_n_[AV]; static float ramp_prev_[AV];   /* build 32: prev ask per voice, for ladder-vs-fade discrimination */
/* build 25: per-voice hot meter so the periodic audio line can NAME the loud voices
   (the 2026-12-19 right-channel-hot electrical SFX had no ID attached to it). */
static float g_hot_v[AV]; static u32 g_hot_t[AV];   /* build 31: full id space (ids are au32(vi)&(AV-1), up to 4095; the old 256-slot array plus vi[0]-only reporting mislabeled the loud voices) */
/* build 26 (RiRi 2026-12-23: "limit those to be impossible to go past 1"): a voice's own volume is capped at 1.0.
   Not sufficient alone (the 1.46-1.58 readings were post-downmix channel SUMS of voices each under 1.0), which is
   what build 25's soft-knee master limiter is for; this is the extra guard on the voice path. SWR_NO_VOICE_CLAMP=1: off */
static int g_vclamp_off(void){ static int c=-1; if(c<0){ const char* e=getenv("SWR_NO_VOICE_CLAMP"); c=e&&e[0]? 1:0; } return c; }
static int g_lim_off(void){ static int c=-1; if(c<0){ const char* e=getenv("SWR_NO_MASTER_LIMIT"); c=e&&e[0]? 1:0; } return c; }
static int g_stop_fade_off(void){ static int c=-1; if(c<0){ const char* e=getenv("SWR_NO_STOP_FADE"); c=e&&e[0]? 1:0; } return c; }
static int g_vol_ramp_off(void){ static int c=-1; if(c<0){ const char* e=getenv("SWR_NO_VOL_RAMP"); c=e&&e[0]? 1:0; } return c; }   /* build 33: yuzu MixRamp/VolumeRamp per-sample envelope; =1 restores per-block steps */
static void hot_note(u32 id, float a){ if(id<AV){ if(a>g_hot_v[id]) g_hot_v[id]=a; g_hot_t[id]=g_hot_tick; } }
static float vol_ramp_hold(u32 id,float ask){
  if(!g_ramp_hold_on()) return ask;
  float est=ramp_est_[id];
  static int ht=-1; if(ht<0){ const char*e=getenv("SWR_RAMP_HOLD_TICKS"); ht=e&&e[0]?atoi(e):8; if(ht<=0)ht=24; }   /* build 32: hold cap 24->8 ticks (40 ms): a real fade lingers at most that long now */
  if(ramp_n_[id]){
    if(ask<ramp_hold_[id]*0.92f){ ramp_n_[id]=0; }   /* build 32: ask keeps DECREASING under the hold = a real fade, not the input ladder: release at once */
    else if(ask>=est*0.98f||ramp_n_[id]>ht){ ramp_n_[id]=0; if(ask>est*0.6f) est=ask; }
    else return ramp_hold_[id];
  } else if(ask<est*g_ramp_gate()&&ask>est*0.05f&&est>1e-4f&&ramp_prev_[id]>=est*0.95f){
    /* build 32: arm only on a one-step drop from a STABLE level (the input-ladder signature: est, then est/6 in one
       tick, then climb). A gradual fade never has prev >= 0.85*est right before dropping below the gate, so menu
       stings and cut sounds fade instead of being held loud for the hold window.
       build 35: the arm gate 0.85 -> 0.95. The dev-34 session (with build 33's per-sample envelope already live)
       still logged 39 ramp holds, all on tiny values (0.12 over 0.03, 0.02 over 0.01): the envelope made the hold
       mostly redundant, and what it still caught were real small fades being held a tick loud. The ladder signature
       is a drop to ~1/6, so 0.95 still arms on it; a gradual fade from 0.95*est no longer does. */
    ramp_hold_[id]=est; ramp_n_[id]=1;
    { static u64 lt; u64 nw=plat_ns(); if(nw-lt>5000000000ull){ lt=nw; LOG("audio: ramp hold: voice %u held at %.2f over an ask of %.2f (gate %.2f, cap %d ticks, SWR_RAMP_GATE=0.55 for the old gate)\n",id,est,ask,g_ramp_gate(),ht); } }
    return est;
  }
  if(ask>=est*0.6f) est=ask;   /* no absolute floor: track whatever level this voice sits at */
  ramp_est_[id]=est; ramp_prev_[id]=ask;
  return ask;
}
static void acapture(const i16*pcm){
  static int checked;static FILE*f;static u32 bytes;static u32 limit=48000*4*12;
  if(!checked){checked=1;const char*seconds=getenv("SWR_DUMP_AUDIO_SECONDS");if(seconds){int n=atoi(seconds);if(n>0&&n<=900)limit=48000*4*(u32)n;}const char*path=getenv("SWR_DUMP_AUDIO");if(path&&*path){f=fopen(path,"wb+");if(f){u8 header[44]={0};fwrite(header,1,44,f);}}}
  if(f&&bytes<limit){fwrite(pcm,1,AF*4,f);bytes+=AF*4;u8 h[44]={0};memcpy(h,"RIFF",4);u32 n=bytes+36;memcpy(h+4,&n,4);memcpy(h+8,"WAVEfmt ",8);n=16;memcpy(h+16,&n,4);h[20]=1;h[22]=2;n=48000;memcpy(h+24,&n,4);n=192000;memcpy(h+28,&n,4);h[32]=4;h[34]=16;memcpy(h+36,"data",4);memcpy(h+40,&bytes,4);fseek(f,0,SEEK_SET);fwrite(h,1,44,f);fseek(f,0,SEEK_END);fflush(f);if(bytes>=limit){fclose(f);f=NULL;}}
}
static void aroutes(ARenderer*r,const u32*ih,const u8*input,u64 size){
  u64 off=64ull+ih[1]+ih[2];if(off+ih[4]>size)return;
  for(u32 i=0;i<ih[4]/0x70;i++){const u8*p=input+off+i*0x70;u32 id=au32(p);if(id<AR){memcpy(r->resources[id],p,0x70);r->resource_valid[id]=1;}}
  {u64 eo=off+ih[4]+(u64)ih[3];u32 n=ih[5]/0xC0;if(n>AE)n=AE;if(eo+(u64)n*0xC0<=size){r->effect_count=n;
    for(u32 i=0;i<n;i++){const u8*e=input+eo+i*0xC0;AEffect*f=&r->effect[i];u64 ph=1469598103934665603ull;for(u32 k=0;k<64;k++){ph^=e[0x20+k];ph*=1099511628211ull;}if(ph!=f->phash||f->type!=e[0]||e[1]){f->rvlog=0;if(f->rv)memset(f->rv,0,sizeof *f->rv);if(f->dly){ADelaySt*D=f->dly;for(int k=0;k<6;k++)adline_free(&D->ln[k]);free(D);f->dly=NULL;}if(f->biq){free(f->biq);f->biq=NULL;}}f->phash=ph;f->order=au32(e+0x18);
      f->type=e[0];f->is_new=e[1];f->enabled=e[2];f->mix=au32(e+4);memcpy(f->param,e+0x20,0xA0);}}}
  {u64 so=off+ih[4]+(u64)ih[3]+ih[5];static int dumped;const char*dp=getenv("SWR_AUDIO_SPLIT_DUMP");
    if(dp&&dumped<60&&ih[9]>=0x20&&so+ih[9]<=size&&au32(input+so+4)){dumped++;FILE*f=fopen(dp,dumped==1?"wb":"ab");if(f){u32 n=ih[9];fwrite(&n,4,1,f);fwrite(input+so,1,n,f);fclose(f);}}}
  {u64 so=off+ih[4]+(u64)ih[3]+ih[5];if(ih[9]>=0x20&&so+ih[9]<=size&&!memcmp(input+so,"SNDH",4)){
      const u8*sp=input+so,*se=sp+ih[9];u32 ni=au32(sp+4),nd=au32(sp+8);const u8*q=sp+0x20;
      for(u32 i=0;i<ni&&q+0x10<=se;i++){if(memcmp(q,"SNDI",4))break;u32 id=au32(q+4),cnt=au32(q+12);if(cnt>4096||q+0x10+4ull*cnt>se)break;
        if(id<ASI){ASplit*t=&r->split[id];t->count=cnt>ASL?ASL:cnt;for(u32 k=0;k<t->count;k++)t->ids[k]=(u16)au32(q+0x10+4*k);}
        q+=0x1C+4ull*cnt;if(q+4<=se&&memcmp(q,"SNDI",4)&&memcmp(q,"SNDD",4)){const u8*z=q;while(z+4<=se&&z<q+64&&memcmp(z,"SNDI",4)&&memcmp(z,"SNDD",4))z+=4;q=z;}}
      for(u32 i=0;i<nd&&q+0xA8<=se;i++,q+=0xA8){if(memcmp(q,"SNDD",4))break;u32 id=au32(q+4);if(id>=ASD)continue;ADest*d=&r->dest[id];
        d->mix=au32(q+0x68);d->used=q[0x9C];for(int k=0;k<24;k++){float v=af32(q+8+k*4);u32 s=id*24+k;   /* build 35: per-bus slider watch */
          if(g_bus_have[s]&&g_bus_last[s]!=v&&isfinite(v)){ static int bsaid; if(bsaid<24&&!getenv("SWR_NO_BUS_LOG")){ bsaid++; LOG("audio: bus gain change: dest %u ch %u %.3f -> %.3f (the game's per-bus slider path; if this never fires the sliders write somewhere else)\n",id,k,g_bus_last[s],v); } }
          g_bus_have[s]=1; g_bus_last[s]=v; d->volume[k]=v; }}}}
  off+=ih[4]+(u64)ih[3]+ih[5]+ih[9];if(off+ih[6]>size)return;
  u32 count=ih[6]/0x930;const u8*p=input+off;
  if(ih[6]>=0x20&&(ih[6]-0x20)%0x930==0){count=au32(p+4);if(count>(ih[6]-0x20)/0x930)return;p+=0x20;}
  for(u32 i=0;i<count;i++,p+=0x930){u32 id=au32(p+0x10);if(id>=AM)continue;AMix*m=&r->mix[id];m->valid=1;m->used=p[0xC];m->count=au32(p+8);if(m->count>24)m->count=24;
    {float v=af32(p);u32 s=ASD+id;   /* build 35: per-bus slider watch on the mix volume itself */
      if(g_bus_have[s]&&g_bus_last[s]!=v&&isfinite(v)){ static int bsaid2; if(bsaid2<24&&!getenv("SWR_NO_BUS_LOG")){ bsaid2++; LOG("audio: bus gain change: mix %u volume %.3f -> %.3f\n",id,g_bus_last[s],v); } }
      g_bus_have[s]=1; g_bus_last[s]=v; m->volume=v;}
    m->dest=au32(p+0x924);memcpy(m->matrix,p+0x24,sizeof m->matrix);}
  off+=ih[6];if(off+ih[7]>size)return;
  for(u32 i=0;i<ih[7]/0x140;i++){p=input+off+i*0x140;if(p[0]==1&&p[1]){u32 count=au32(p+0x120);if(count>AC)count=AC;r->sink_count=count;memcpy(r->sink_inputs,p+0x124,count);
    const float defaults[4]={1.f,.707f,.251f,.707f};
    for(int k=0;k<4;k++)r->downmix[k]=p[0x12B]?af32(p+0x12C+k*4):defaults[k];}}
}
/* Device sink channel order: FL, FR, center, LFE, rear L, rear R.
   Coefficients come from the audren device-sink ABI (or standard defaults).
   Keep source buffers untouched; other sinks/mixes may still reference them. */
static float astereo_sample(const ARenderer*r,int n,int ch,float volume){
  extern int g_opt_audio_surround_downmix;
  if(g_opt_audio_surround_downmix&&r->sink_count==6){
    const int inputs[4]={ch,2,3,4+ch};float sum=0;
    for(int k=0;k<4;k++){u32 source=r->sink_inputs[inputs[k]];
      if(source<24)sum+=r->samples[(size_t)source*AF+n]*r->downmix[k];}
    return sum*volume;
  }
  u32 source=r->sink_count?r->sink_inputs[ch<r->sink_count?ch:0]:(u32)ch;
  if(source>=24)source=ch;
  return r->samples[(size_t)source*AF+n]*volume;
}
static float amb(float mb){return powf(10.f,mb/2000.f);}   /* millibels to linear gain */
static void areverb_setup(AReverb*v,const u8*q){
  if(!memcmp(v->key,q,0x48))return;memcpy(v->key,q,0x48);
  const float fs=48000.f;float room_hf=af32(q+0x18),ref_hf=af32(q+0x1C),decay=af32(q+0x20),hf_ratio=af32(q+0x24);
  float refl_delay=af32(q+0x38),rev_delay=af32(q+0x3C),diffusion=af32(q+0x34),density=af32(q+0x40);
  if(!(ref_hf>20.f&&ref_hf<20000.f))ref_hf=5000.f;if(!(decay>=0.1f&&decay<=20.f))decay=decay<0.1f?0.1f:20.f;
  if(!(hf_ratio>=0.1f&&hf_ratio<=2.f))hf_ratio=hf_ratio<0.1f?0.1f:2.f;
  if(!(refl_delay>=0&&refl_delay<=0.3f))refl_delay=refl_delay<0?0:0.3f;if(!(rev_delay>=0&&rev_delay<=0.1f))rev_delay=rev_delay<0?0:0.1f;
  if(!(diffusion>=0&&diffusion<=100.f))diffusion=100.f;if(!(density>=0&&density<=100.f))density=100.f;
  v->room=amb(af32(q+0x28));v->hf=amb(room_hf);if(v->hf>1)v->hf=1;v->refl=amb(af32(q+0x2C));v->rev=amb(af32(q+0x30));
  v->dry=af32(q+0x44);if(!(v->dry>=0&&v->dry<=1))v->dry=v->dry>1?1:0;
  float w=2.f*3.14159265f*ref_hf/fs;v->inlp_c=1.f-expf(-w);   /* one-pole split at the reference frequency */
  v->refl_d=(u32)(refl_delay*fs);v->rev_d=v->refl_d+(u32)(rev_delay*fs);
  static const u32 base[4]={1433,1601,1867,2053};float scale=0.6f+0.4f*density/100.f;
  for(int k=0;k<4;k++){v->len[k]=(u32)(base[k]*scale);
    float t=(float)v->len[k]/fs;v->g[k]=powf(10.f,-3.f*t/decay);
    /* HF damping: a one-pole low-pass whose gain at the reference frequency gives the HF decay time decay*hf_ratio */
    float ghf=powf(10.f,-3.f*t/(decay*(hf_ratio<1.f?hf_ratio:1.f))),want=ghf/v->g[k],a=0;
    if(want<0.999f){float lo=0,hi=0.999f;for(int it=0;it<40;it++){float m=(lo+hi)*0.5f,mag=(1-m)/sqrtf(1-2*m*cosf(w)+m*m);if(mag>want)lo=m;else hi=m;}a=(lo+hi)*0.5f;}
    v->damp[k]=a;}
  v->diff=0.6f*diffusion/100.f;v->ap_len[0]=(u32)(142*scale)+1;v->ap_len[1]=(u32)(379*scale)+1;
}
static void areverb(AReverb*v,float*const*io,int nch,int lfe){
  static const u32 taps[4]={0,211,523,877};static const float tapg[4]={0.5f,0.4f,0.3f,0.25f};
  for(int n=0;n<AF;n++){float x=0;int used=0;for(int c=0;c<nch;c++)if(io[c]&&c!=lfe){x+=io[c][n];used++;}if(used)x/=(float)used;
    v->inlp+=(x-v->inlp)*v->inlp_c;x=(v->inlp+(x-v->inlp)*v->hf)*v->room;
    u32 p=v->pos;v->pre[p&(RV_PRE-1)]=x;
    float early=0;for(int t=0;t<4;t++)early+=v->pre[(p-v->refl_d-taps[t])&(RV_PRE-1)]*tapg[t];early*=v->refl;
    float u=v->pre[(p-v->rev_d)&(RV_PRE-1)];
    for(int a=0;a<2;a++){float d=v->ap[a][(p-v->ap_len[a])&(RV_AP-1)],y=d-v->diff*u;v->ap[a][p&(RV_AP-1)]=u+v->diff*y;u=y;}
    float o[4],sum=0;for(int k=0;k<4;k++){o[k]=v->line[k][(p-v->len[k])&(RV_LINE-1)];v->lp[k]=o[k]+(v->lp[k]-o[k])*v->damp[k];o[k]=v->lp[k];sum+=o[k];}
    for(int k=0;k<4;k++){float f=(o[k]-0.5f*sum)*v->g[k]+u;if(!isfinite(f))f=0;v->line[k][p&(RV_LINE-1)]=f;}   /* Householder feedback */
    float late=v->rev*0.5f,wl=early+(o[0]+o[2])*late,wr=early+(o[1]+o[3])*late;v->pos=p+1;
    float wet[6]={wl,wr,0.5f*(wl+wr),0,early+(o[0]-o[3])*late,early+(o[1]-o[2])*late};
    if(nch==1)wet[0]=0.5f*(wl+wr);
    for(int c=0;c<nch;c++)if(io[c])io[c][n]=io[c][n]*v->dry+(c==lfe?0:wet[c<6?c:0]);}
}
/* effects of one mix, run after its voices and child mixes are summed and before it is routed on. Only I3DL2 reverb
   is modelled; a disabled in-place effect is a bypass, as on the console */
/* build 28: effects run in ProcessingOrder order (EffectInParameterVersion1.ProcessingOrder @0x18),
   the order the console's command list uses. Type 3 (Delay) and 6 (BiquadFilter) are modelled per
   the Ryujinx reference equations; everything else logs a type-aware decode of its param block. */
static int aeff_kills(void){ static int v; if(!v){ v = (getenv("SWR_NO_EFFECT_DELAY")?1:0) | (getenv("SWR_NO_EFFECT_BIQ")?2:0); } return v; }
static void adelay_setup(ADelaySt*D, const u8*p, int recre, u32 mix){
  u16 ch=p[14]|((u16)p[15]<<8), chmax=p[12]|((u16)p[13]<<8);
  u32 dmax=au32(p+16), dt=au32(p+20), rate=au32(p+24);
  D->ing=q14(au32(p+28)); D->fbg=q14(au32(p+32)); D->outg=q14(au32(p+36));
  D->dryg=q14(au32(p+40)); D->spread=q14(au32(p+44)); D->lpamt=q14(au32(p+48));
  D->fbraw=D->fbg; D->ch=ch; D->chmax=chmax; D->dmax=dmax; D->dtime=dt; D->rate=rate;
  D->mono=(ch==1);
  if(ch!=1&&ch!=2&&ch!=4&&ch!=6) return;
  float fbs=D->fbg*0.98f;                       /* DelayState.UpdateParameter */
  float base=(1.0f-D->spread)*fbs;
  float cross=(ch==4||ch==6)? D->spread*0.5f*fbs : D->spread*fbs;
  for(int k=0;k<6;k++) for(int i=0;i<6;i++) D->m[k][i]=0;
  if(ch==1){ D->m[0][0]=D->fbraw; }
  else if(ch==2){ D->m[0][0]=D->m[1][1]=base; D->m[0][1]=D->m[1][0]=cross; }
  else if(ch==4){ float R0[4]={base,cross,cross,0},R1[4]={cross,base,0,cross},R2[4]={cross,0,base,cross},R3[4]={0,cross,cross,base};
    for(int i2=0;i2<4;i2++){D->m[0][i2]=R0[i2];D->m[1][i2]=R1[i2];D->m[2][i2]=R2[i2];D->m[3][i2]=R3[i2];} }
  else { float R[6][6]={{base,0,cross,0,cross,0},{0,base,cross,0,0,cross},{cross,cross,base,0,0,0},
                   {0,0,0,D->fbraw,0,0},{cross,0,0,0,base,cross},{0,cross,0,0,cross,base}};
    for(int k=0;k<6;k++) for(int i=0;i<6;i++) D->m[k][i]=R[k][i]; }
  if(!recre && D->inited && D->ch==ch && D->dmax==dmax && D->dtime==dt && D->rate==rate) return;   /* gains only, as UpdateParameter */
  u32 khz=(u32)((i32)rate/16384)/1000;          /* FixedPointHelper.ToInt(SampleRate,14)/1000 */
  u32 maxn=khz*dmax, cnt=khz*dt; if(cnt>maxn) cnt=maxn;   /* GetSampleCount = round(rate*time) */
  for(int k=0;k<6;k++){
    if(!adline_alloc(&D->ln[k], maxn+1)) return;
    D->ln[k].cur=0; D->ln[k].last=cnt? cnt-1 : 0; D->z[k]=0; }
  D->inited=1;
  static int said; if(said<4){ said++; LOG("audio: effect type 3 (Delay) modelled on mix %u: %u ch, delay %u/%u ms, rate %u kHz, in %.3f fb %.3f out %.3f dry %.3f spread %.3f lp %.3f\n",
    mix, (u32)ch, dt, dmax, khz, D->ing, D->fbg, D->outg, D->dryg, D->spread, D->lpamt); }
}
static void aeffects_run(ARenderer*r,u32 mix){
  u32 n=r->effect_count; if(n>AE)n=AE;
  u32 ord[AE]; for(u32 i=0;i<n;i++) ord[i]=i;
  for(u32 i=1;i<n;i++){ u32 k=ord[i], j=i;      /* stable sort by ProcessingOrder, then index */
    while(j && r->effect[ord[j-1]].order > r->effect[k].order){ ord[j]=ord[j-1]; j--; } ord[j]=k; }
  static float tmp[6][AF];
  for(u32 ii=0;ii<n;ii++){ u32 i=ord[ii]; AEffect*f=&r->effect[i]; if(f->mix!=mix||!f->enabled)continue;
    const u8*q=f->param;
    if(f->type==5){int nch=au32(q+0xE)&0xFFFF;if(nch<1||nch>6){static u32 w5;if(w5++<3)LOG("audio: t5 Reverb skipped on mix %u: channel count %u outside 1..6 (effect stays bypassed)\n",mix,(u32)(au32(q+0xE)&0xFFFF));continue;}
      if(!f->rv){f->rv=calloc(1,sizeof *f->rv);if(!f->rv)continue;}
      areverb_setup(f->rv,q);
      if(!f->rvlog){f->rvlog=1;LOG("audio: effect type 5 (Reverb I3DL2) active on mix %u: %u ch, room %.0f mB refl %.0f mB rev %.0f mB dry %.2f, in-map %d %d %d %d %d %d\n",mix,(u32)nch,af32(q+0x28),af32(q+0x2C),af32(q+0x30),af32(q+0x44),(int)(signed char)q[0],(int)(signed char)q[1],(int)(signed char)q[2],(int)(signed char)q[3],(int)(signed char)q[4],(int)(signed char)q[5]);}   /* build 31: the reverb ran silently until now; this proves the send bus is getting room sound (first suspect on the loud-voices report) */
      float*io[6]={0};
      for(int c=0;c<nch;c++){int in=(signed char)q[c],out=(signed char)q[6+c];if(in<0||in>=24||out<0||out>=24)continue;
        float*src=r->samples+((size_t)mix*24+in)*AF,*dst=r->samples+((size_t)mix*24+out)*AF;if(dst!=src)memcpy(dst,src,AF*sizeof(float));io[c]=dst;}
      areverb(f->rv,io,nch,nch==6?3:-1);}
    else if(f->type==3 && !(aeff_kills()&1)){
      u16 ch=q[14]|((u16)q[15]<<8);
      if(ch!=1&&ch!=2&&ch!=4&&ch!=6)continue;
      if(!f->dly){ f->dly=calloc(1,sizeof *f->dly); if(!f->dly)continue; adelay_setup(f->dly,q,1,mix); }
      else adelay_setup(f->dly,q,0,mix);
      ADelaySt*D=f->dly; if(!D->inited)continue;
      float*src[6],*dst[6],*out[6]; int same=1, bad=0;
      for(int k=0;k<ch;k++){ int ik=(signed char)q[k], ok=(signed char)q[6+k];
        if(ik<0||ik>=24||ok<0||ok>=24){ bad=1; break; }
        src[k]=r->samples+((size_t)mix*24+ik)*AF; dst[k]=r->samples+((size_t)mix*24+ok)*AF;
        if(src[k]!=dst[k]) same=0; }
      if(bad) continue;   /* invalid channel map this block: skip the effect, as the console would fail the command */
      if(!same){ for(int k=0;k<ch;k++){ memcpy(tmp[k],src[k],AF*sizeof(float)); src[k]=tmp[k]; out[k]=tmp[k]; } }
      else { for(int k=0;k<ch;k++) out[k]=dst[k]; }
      float lpfb=0.95f*D->lpamt, lpbase=1.0f-lpfb;
      for(u32 s=0;s<AF;s++){
        float in64[6],dl[6],tv[6];
        for(int k=0;k<ch;k++){ in64[k]=src[k][s]*64.0f; dl[k]=adline_read(&D->ln[k]); }
        for(int k=0;k<ch;k++){ float t=in64[k]*D->ing;
          for(int j=0;j<ch;j++) t+=dl[j]*D->m[k][j]; tv[k]=t; }
        for(int k=0;k<ch;k++){ float lp=lpfb*D->z[k]+tv[k]*lpbase; D->z[k]=lp; adline_update(&D->ln[k],lp); }
        for(int k=0;k<ch;k++) out[k][s]=(in64[k]*D->dryg+dl[k]*D->outg)/64.0f; }
      if(!same){ for(int k=0;k<ch;k++) memcpy(dst[k],out[k],AF*sizeof(float)); }
      }
    else if(f->type==6 && !(aeff_kills()&2)){
      u8 ch=q[36];
      if(ch!=1&&ch!=2&&ch!=4&&ch!=6)continue;
      if(!f->biq){ f->biq=calloc(1,sizeof *f->biq); if(!f->biq)continue; }
      ABiqSt*B=f->biq;
      float n0=af32(q+16),n1=af32(q+20),n2=af32(q+24),d0=af32(q+28),d1=af32(q+32);
      static int bsaid; if(!bsaid){ bsaid=1; LOG("audio: effect type 6 (BiquadFilter) modelled on mix %u: %u ch, b=(%.4f %.4f %.4f) a=(%.4f %.4f)\n",mix,(u32)ch,n0,n1,n2,d0,d1); }
      int same=1;
      for(int k=0;k<ch;k++){ int ik=(signed char)q[k], ok=(signed char)q[6+k];
        if(ik<0||ik>=24||ok<0||ok>=24){ same=0; break; } }
      for(int k=0;k<ch;k++){ int ik=(signed char)q[k], ok=(signed char)q[6+k];
        if(ik<0||ik>=24||ok<0||ok>=24)continue;
        float*src=r->samples+((size_t)mix*24+ik)*AF,*dst=r->samples+((size_t)mix*24+ok)*AF;
        if(!same){ memcpy(tmp[k],src,AF*sizeof(float)); src=tmp[k]; }
        if(src!=dst) memcpy(dst,src,AF*sizeof(float));
        /* ProcessBiquadFilter: transposed DF-II, feedback stored pre-negated and ADDED */
        for(u32 s=0;s<AF;s++){ float x=src[s];
          float o=x*n0+B->s0[k];
          B->s0[k]=x*n1+o*d0+B->s1[k];
          B->s1[k]=x*n2+o*d1;
          dst[s]=o; } }
      }
    else if(f->type==2){
      /* build 29: AuxiliaryBuffer = the CPU<->DSP ring bridge (reference AuxiliaryBufferCommand.cs):
         the mix output cast to int into the guest send ring, the game's own CPU code processes it
         and writes the guest return ring, we cast back into the mix. The reference converts with RAW
         truncating casts (DataSourceHelper.ToInt = ConvertToVector256Int32, no scaling anywhere), so
         the ring's int scale is not pinned by data: discovery (read-only, default) dumps the ring
         headers and the first samples once, and the bridge itself runs only with
         SWR_EFFECT_AUX_BRIDGE=1 until a session's log confirms the scale. Kill: SWR_NO_EFFECT_AUX=1. */
      static u8 adone[AE];
      u32 ach=au32(q+48), cmax=au32(q+56);
      u64 si=au64(q+64), ss=au64(q+72), ri=au64(q+80), rs=au64(q+88);
      int aok = ach==1||ach==2||ach==4||ach==6;
      if(aok && !(cmax>0 && cmax<=(1u<<24))) aok=0;
      if(aok && !(si&&ss&&ri&&rs)) aok=0;
      if(aok){ MemBlock mb; mem_query(ss,&mb); if(mb.state==MS_FREE||mb.state==MS_INACCESSIBLE||!(mb.perm&PERM_W)||ss<mb.addr||ss+(u64)cmax*4>mb.addr+mb.size) aok=0;
               mem_query(rs,&mb); if(mb.state==MS_FREE||mb.state==MS_INACCESSIBLE||!(mb.perm&PERM_R)||rs<mb.addr||rs+(u64)cmax*4>mb.addr+mb.size) aok=0;
               mem_query(si,&mb); if(mb.state==MS_FREE||mb.state==MS_INACCESSIBLE) aok=0;
               mem_query(ri,&mb); if(mb.state==MS_FREE||mb.state==MS_INACCESSIBLE) aok=0; }
      if(aok){ for(u32 k=0;k<ach;k++){ int ik=(signed char)q[k], okk=(signed char)q[6+k]; if(ik<0||ik>=24||okk<0||okk>=24){ aok=0; break; } } }
      if(getenv("SWR_EFFECT_AUX_BRIDGE") && aok && !getenv("SWR_NO_EFFECT_AUX")){
        for(u32 k=0;k<ach;k++){ int ik=(signed char)q[k], okk=(signed char)q[6+k];
          float*src=r->samples+((size_t)mix*24+ik)*AF,*dst=r->samples+((size_t)mix*24+okk)*AF;
          u32 w=gr32(si+4);                        /* SendBufferInfo WriteOffset */
          if(w<=cmax){ u32 t=w; for(u32 s=0;s<AF;s++){ i32 v=(i32)src[s]; gw32(ss+(u64)t*4,(u32)v); if(++t>=cmax)t=0; } gw32(si+4,(w+AF)%cmax); }
          u32 rd=gr32(ri+0);                       /* ReturnBufferInfo ReadOffset */
          if(rd<=cmax){ u32 t=rd; for(u32 s=0;s<AF;s++){ i32 v=(i32)gr32(rs+(u64)t*4); dst[s]=(float)v; if(++t>=cmax)t=0; } gw32(ri+0,(rd+AF)%cmax); }
          else { for(u32 s=0;s<AF;s++) dst[s]=0; } } }
      if(!adone[i]){ adone[i]=1;
        LOG("audio: t2 AuxiliaryBuffer ring bridge (mix %u): ch=%u countMax=%u sendInfo=%llx sendStore=%llx retInfo=%llx retStore=%llx %s\n",
          mix,ach,cmax,(unsigned long long)si,(unsigned long long)ss,(unsigned long long)ri,(unsigned long long)rs,
          aok? "params valid, bridge available behind SWR_EFFECT_AUX_BRIDGE=1":"params INVALID, bridging skipped");
        if(aok){ for(int ring=0;ring<2;ring++){ u64 info= ring? ri: si; u64 store= ring? rs: ss; u32 off= gr32(info+ (ring? 0u: 4u));
            LOG("audio: t2 ring%d header offset %u first16:", ring, off);
            for(int s=0;s<16;s++){ u32 t=off+(u32)s; if(t>=cmax&&cmax) t%=cmax; i32 v=(i32)gr32(store+(u64)t*4); LOG(" %d", v); }
            LOG("\n"); } } } }
    else{static u32 warned;if(f->type<32&&!(warned&(1u<<f->type))){warned|=1u<<f->type;
      LOG("audio: effect type %u is not modelled (mix %u)\n",f->type,mix);
      {char hx[0xA0*3+1];u32 nn=0xA0;for(u32 k=0;k<nn;k++)snprintf(hx+k*3,4,"%02x ",f->param[k]);hx[nn*3-1]=0;
       LOG("audio: effect type %u full %u param bytes (mix %u, enabled %u):\n%s\n",f->type,nn,mix,(u32)f->enabled,hx);}
      if(f->type==1){ LOG("audio: t1 BufferMix: in");for(int k=0;k<8;k++)LOG(" %d",(signed char)q[k]);
        LOG(" out");for(int k=0;k<8;k++)LOG(" %d",(signed char)q[24+k]);
        LOG(" vols");for(int k=0;k<8;k++)LOG(" %.4f",af32(q+48+k*4)); LOG(" MixesCount=%u\n",au32(q+144)); }
      else if(f->type==2){ LOG("audio: t2 AuxiliaryBuffer (CPU-DSP ring bridge): in");for(int k=0;k<8;k++)LOG(" %d",(signed char)q[k]);
        LOG(" out");for(int k=0;k<8;k++)LOG(" %d",(signed char)q[24+k]);
        LOG(" ch=%u rate=%u storage=%u chmax=%u sendInfo=%llx sendStore=%llx retInfo=%llx retStore=%llx mixBufSampleSize=%u totalSamples=%u mixBufSampleCount=%u\n",
          au32(q+48),au32(q+52),au32(q+56),au32(q+60),(unsigned long long)au64(q+64),(unsigned long long)au64(q+72),(unsigned long long)au64(q+80),(unsigned long long)au64(q+88),
          au32(q+96),au32(q+100),au32(q+104)); }
      else if(f->type==3){ LOG("audio: t3 Delay (kill switch active): chmax=%u ch=%u dmax=%u dtime=%u rate=%u ing=%.4f fbg=%.4f outg=%.4f dryg=%.4f spread=%.4f lp=%.4f\n",
          (u32)(q[12]|((u16)q[13]<<8)),(u32)(q[14]|((u16)q[15]<<8)),au32(q+16),au32(q+20),au32(q+24),q14(au32(q+28)),q14(au32(q+32)),q14(au32(q+36)),q14(au32(q+40)),q14(au32(q+44)),q14(au32(q+48))); }
      else if(f->type==6){ LOG("audio: t6 BiquadFilter (kill switch active): b=(%.4f %.4f %.4f) a=(%.4f %.4f) ch=%u status=%u\n",
          af32(q+16),af32(q+20),af32(q+24),af32(q+28),af32(q+32),(u32)q[36],(u32)q[37]); }
      else if(f->type==7){ LOG("audio: t7 Limiter not modelled (LimiterParameter.cs layout): in");for(int k=0;k<6;k++)LOG(" %d",(int)(signed char)q[k]);
        LOG(" out");for(int k=0;k<6;k++)LOG(" %d",(int)(signed char)q[6+k]);
        LOG(" chmax=%u ch=%u rate=%u latmax=%u attack=%u release=%u lat=%u atkcoef=%.4f relcoef=%.4f thr=%.4f ingain=%.4f outgain=%.4f dbmin=%d dbmax=%d status=%u",(u32)(q[12]|((u16)q[13]<<8)),(u32)(q[14]|((u16)q[15]<<8)),(u32)au32(q+16),(u32)au32(q+20),(u32)au32(q+24),(u32)au32(q+28),(u32)au32(q+32),af32(q+36),af32(q+40),af32(q+44),af32(q+48),af32(q+52),ai32(q+56),ai32(q+60),(u32)au32(q+64));
        LOG("\n"); }   /* build 31: reference-layout decode (was 4 raw floats); LimiterParameter.cs Pack=1 offsets */
      else if(f->type==9){ LOG("audio: t9 Compressor not modelled (CompressorParameter.cs layout): in");for(int k=0;k<6;k++)LOG(" %d",(int)(signed char)q[k]);
        LOG(" out");for(int k=0;k<6;k++)LOG(" %d",(int)(signed char)q[6+k]);
        LOG(" chmax=%u ch=%u rate=%u thr=%.4f ratio=%.4f attack=%u release=%u ingain=%.4f atkcoef=%.4f relcoef=%.4f outgain=%.4f status=%u makeup=%u",(u32)(q[12]|((u16)q[13]<<8)),(u32)(q[14]|((u16)q[15]<<8)),(u32)au32(q+16),af32(q+20),af32(q+24),(u32)au32(q+28),(u32)au32(q+32),af32(q+36),af32(q+40),af32(q+44),af32(q+48),(u32)au32(q+52),(u32)q[56]);
        LOG("\n"); }   /* build 31: CompressorParameter.cs Pack=1 offsets */
      else { LOG("audio: t%u decode: in",(u32)f->type);for(int k=0;k<12;k++)LOG(" %d",(signed char)q[k]);
        LOG(" out@24");for(int k=0;k<12;k++)LOG(" %d",(signed char)q[24+k]);
        LOG(" u32@48=%u floats@48",au32(q+48));for(int k=0;k<4;k++)LOG(" %.4f",af32(q+48+k*4));
        LOG(" floats@64");for(int k=0;k<4;k++)LOG(" %.4f",af32(q+64+k*4)); LOG("\n"); } }}}
}
static void agroups(ARenderer*r,double*e){for(int g=0;g<4;g++)for(int c=0;c<6;c++){const float*x=r->samples+((size_t)24+g*6+c)*AF;for(int n=0;n<AF;n++)e[g]+=(double)x[n]*x[n];}}
static void aeffects(ARenderer*r,u32 mix){
  static int on=-1;static double e[2][4];static u32 ticks;if(on<0)on=getenv("SWR_AUDIO_GROUP_TRACE")!=NULL;   /* RMS per 6-buffer group of submix 1, before/after its effects */
  if(!on||mix!=1){aeffects_run(r,mix);return;}
  agroups(r,e[0]);aeffects_run(r,mix);agroups(r,e[1]);
  if(++ticks%200==0){LOG("audio groups: before %.4f %.4f %.4f %.4f  after %.4f %.4f %.4f %.4f\n",sqrt(e[0][0]/48000),sqrt(e[0][1]/48000),sqrt(e[0][2]/48000),sqrt(e[0][3]/48000),sqrt(e[1][0]/48000),sqrt(e[1][1]/48000),sqrt(e[1][2]/48000),sqrt(e[1][3]/48000));memset(e,0,sizeof e);}
}
/* SWR_AUDIO_ROUTE_TRACE=1: once a second, when it changed, log the effects, splitters, mixes and which mix/splitter
   the playing voices use (what the mixer below does and does not model) */
static void aroute_trace(ARenderer*r,const u32*ih,const u8*input,u64 size,const u8*voices,u32 count){
  static int on=-1;static u64 last;if(on<0)on=getenv("SWR_AUDIO_ROUTE_TRACE")!=NULL;if(!on||r->ticks%200)return;
  u64 off=64ull+ih[1]+ih[2]+ih[4]+ih[3];if(off+ih[5]+ih[9]>size)return;
  char line[4096];int n=0;u64 sig=1469598103934665603ull;
#define AT_ADD(...) do{int k_=snprintf(line+n,sizeof line-n,__VA_ARGS__);if(k_>0&&n+k_<(int)sizeof line)n+=k_;}while(0)
  for(u32 i=0;i<ih[5]/0xC0;i++){const u8*e=input+off+i*0xC0;if(!e[0])continue;AT_ADD(" E%u:t%u en%u mix%u",i,e[0],e[2],au32(e+4));
    if(e[0]==1){u32 c=au32(e+0x20+48+96);if(c>24)c=24;AT_ADD("[");for(u32 k=0;k<c;k++)AT_ADD("%d>%d*%.2f ",(signed char)e[0x20+k],(signed char)e[0x20+24+k],af32(e+0x20+48+k*4));AT_ADD("]");}
    if(e[0]==5){const u8*q=e+0x20;AT_ADD("[in");for(int k=0;k<6;k++)AT_ADD(" %d",(signed char)q[k]);AT_ADD(" out");for(int k=0;k<6;k++)AT_ADD(" %d",(signed char)q[6+k]);
      AT_ADD(" ch%u room%.0f refl%.0f rev%.0f dry%.2f st%u]",au32(q+0xE)&0xFFFF,af32(q+0x28),af32(q+0x2C),af32(q+0x30),af32(q+0x44),q[0x48]);}
    if(e[0]==2){u32 c=au32(e+0x20+48);if(c>24)c=24;AT_ADD("[");for(u32 k=0;k<c;k++)AT_ADD("%d>%d ",(signed char)e[0x20+k],(signed char)e[0x20+24+k]);AT_ADD("]");}}
  off+=ih[5];
  if(ih[9]>=0x20){const u8*h=input+off;AT_ADD(" | split %.4s info %u data %u",(const char*)h,au32(h+4),au32(h+8));
}
  AT_ADD(" | mixes");for(u32 id=0;id<AM;id++){AMix*m=&r->mix[id];if(!m->valid||!m->used)continue;AT_ADD(" M%u>%d v%.2f c%u",id,(int)m->dest,m->volume,m->count);
    if(id){AT_ADD("{");for(u32 a=0;a<m->count;a++)for(u32 b=0;b<24;b++)if(m->matrix[a][b])AT_ADD("%u>%u:%.2f ",a,b,m->matrix[a][b]);AT_ADD("}");}}
  u32 hist[8][3];int nh=0;
  for(u32 i=0;i<count;i++){const u8*vi=voices+i*0x170;if(!vi[9]||vi[0xA]!=0)continue;u32 mix=au32(vi+0x58),sp=au32(vi+0x5C);int f=-1;
    for(int k=0;k<nh;k++)if(hist[k][0]==mix&&hist[k][1]==sp)f=k;if(f<0&&nh<8){f=nh++;hist[f][0]=mix;hist[f][1]=sp;hist[f][2]=0;}if(f>=0)hist[f][2]++;}
  for(u32 i=0;i<count;i++){const u8*vi=voices+i*0x170;if(!vi[9]||vi[0xA]!=0)continue;for(int w=0;w<4;w++){const u8*wb=vi+0x60+w*0x38;
    if(au64(wb)&&wb[0x18])AT_ADD(" L%u:%d,%d cnt%d ls%u le%u",au32(vi)&(AV-1),ai32(wb+0x10),ai32(wb+0x14),ai32(wb+0x1C),au32(wb+0x30),au32(wb+0x34));}}
  AT_ADD(" | voices");for(int k=0;k<nh;k++)AT_ADD(" mix%d/split%d x%u",(int)hist[k][0],(int)hist[k][1],hist[k][2]);
#undef AT_ADD
  for(int k=0;k<n;k++)sig=(sig^(u8)line[k])*1099511628211ull;
  if(sig!=last){last=sig;LOG("audio route:%s\n",line);}
}
extern int g_opt_audio_eos_sample_count;
static void audio_eos_env(void){ static int done; if(!done){ done=1; if(getenv("SWR_AUDIO_OLD_EOS")) g_opt_audio_eos_sample_count=0; } }   /* tests only */
/* 1: take the update's voice changes and report status, but mix nothing (main.c audren_update: no 5 ms has passed) */
int g_audio_status_only;
void audio_render(SvcObj*o,const u32*ih,const u8*input,u64 size,const u8*voices,u32 count,u8*status){
  audio_eos_env();
  if(!o->u[4]){ARenderer*r=calloc(1,sizeof *r);if(!r)return;r->voices=calloc(AV,sizeof(AVoice));r->samples=calloc(AM*24*AF,sizeof(float));if(!r->voices||!r->samples){free(r->voices);free(r->samples);free(r);return;}o->u[4]=(u64)(size_t)r;}
  ARenderer*r=(ARenderer*)(size_t)o->u[4];aroutes(r,ih,input,size);aroute_trace(r,ih,input,size,voices,count);memset(r->samples,0,AM*24*AF*sizeof(float));u32 active=0;
  /* A voice's state belongs to its slot in the update, as on the console: unused slots carry id 0, and keying the state
     by id let each of them clear voice 0 ("not in use"). In Metroid Prime 4 that is the music's left channel: 5 ms of
     every 4.8 s buffer played, the rest dropped, so the sound came out of the right side only */
  for(u32 i=0;i<count;i++){const u8*vi=voices+i*0x170;u32 id=au32(vi)&(AV-1);AVoice*v=&r->voices[i&(AV-1)];u8 in_use=vi[9],play=vi[0xA];
    if(vi[8]){atrace_voice("new",id,v,vi,NULL);aclear(v,1);memset(v,0,sizeof *v);}
    if(!in_use){if(v->nq){atrace_voice("unused",id,v,vi,NULL);aclear(v,1);}v->was_playing=0;}
    else{
      u32 head=au32(vi+0x40)&3;
      for(u32 x=0;x<4;x++){int slot=(head+x)&3;const u8*wb=vi+0x60+slot*0x38;
        if(wb[0x1A])v->submitted[slot]=0;
        else if(au64(wb)&&au64(wb+8)&&!v->submitted[slot]){v->submitted[slot]=1;atrace_voice("submit",id,v,vi,wb);ABuffer b=adecode(v,vi,wb,slot);
          if(b.pcm&&v->starved){g_audio_gaps++;v->starved=0;}   /* it had run dry and the game kept going: a real gap */
          if(b.pcm&&v->nq<8)v->q[v->nq++]=b;else{free(b.pcm);v->consumed++;if(!v->format_warned){v->format_warned=1;WARN("audio: voice %u buffer rejected, format=%u channels=%u start=%d end=%d bytes=%llu\n",id,vi[0xB],au32(vi+0x18),ai32(wb+0x10),ai32(wb+0x14),(unsigned long long)au64(wb+8));}}}}
      for(u8 n=vi[0x159];n&&v->nq;n--){apop(v);v->position=0;}
      if(play==1&&v->was_playing){atrace_voice("stop",id,v,vi,NULL);
        if(g_stop_fade_off()||!v->nq){aclear(v,1);memset(v->filter,0,sizeof v->filter);}
        else { v->stopping=1; v->fade_n=6; }   /* build 32: fade the stop out over ~30 ms instead of cutting (dread-ref StopSound fades over fade_time); SWR_NO_STOP_FADE=1: the old cut */ }
      v->was_playing=play!=1;
      {   /* build 32: state 2 is officially Pause (dread-ref port/runtime/include/nn/audio.h: PlayState {Play=0,Stop=1,Pause=2}).
             The Dec-19 keep-mixing gate fixed 5-65 ms input parks but let a voice parked across a whole menu keep playing
             (RiRi: sounds outlive menus). Mix through a park only up to SWR_PARK_MAX ticks (default 40 = 200 ms); past that
             stay queued and silent. SWR_PARK_MAX=0 or SWR_AUDIO_PLAY2=0: the old infinite hold. */
        static int pmax=-1; if(pmax<0){ const char*e=getenv("SWR_PARK_MAX"); pmax=e&&e[0]?atoi(e):40; }
        if(play==2){ if(!v->park_t) v->park_t=r->ticks;
          v->playing= (!pmax || (r->ticks-(u32)v->park_t)<=(u32)pmax) && g_play2_hold();
          if(!v->playing){ static u32 psaid; if(psaid<6){ psaid++; LOG("audio: voice %u paused %u ticks (> %u): mixing stopped while parked, queue kept (SWR_PARK_MAX=0: old infinite hold)\n",id,(u32)(r->ticks-v->park_t),pmax); } } }
        else { v->park_t=0; v->playing= play==0||(play==1&&v->stopping); }
        if(v->stopping){ if(v->fade_n) v->fade_n--; else { v->stopping=0; aclear(v,1); memset(v->filter,0,sizeof v->filter); } } }
      if(((play==0||(play==2&&g_play2_hold()))||v->stopping)&&v->nq&&o->u[3]==0&&!g_audio_status_only){active++;u32 rate=au32(vi+0xC);float pitch=af32(vi+0x1C),volume=af32(vi+0x20);volume=vol_ramp_hold(id,volume);if(!g_vclamp_off() && volume>1.0f){ volume=1.0f; g_voice_clamped++; }if(v->stopping) volume*=(float)(v->fade_n+1)/7.0f;   /* build 32: stop-fade ramp */
      float v0=v->vol_prev, dv=volume-v0; if(g_vol_ramp_off()){ v0=volume; dv=0; }
      { static int vrsaid; if(!vrsaid && !g_vol_ramp_off()){ vrsaid=1; LOG("audio: voice volume ramp active: each block's samples get a linear envelope from the last applied volume to this block's (yuzu MixRampCommand semantics; SWR_NO_VOL_RAMP=1: steps)\n"); } }
      v->vol_prev=volume;if(!rate||rate>192000)rate=48000;if(!(pitch>0)||pitch>8)pitch=1;
        double step=(double)rate*pitch/48000.0;v->step=step;u32 mix=au32(vi+0x58),spl=au32(vi+0x5C);
        const ASplit*st= mix>=AM&&spl<ASI&&r->split[spl].count? &r->split[spl] : NULL;   /* routed through a splitter */
        if(mix>=AM)mix=0;u32 nc=r->mix[mix].valid?r->mix[mix].count:2;if(nc>24)nc=24;
        if(!r->logged_voice){r->logged_voice=1;LOG("audio: first voice %u, format %u, %u channels, %u Hz, volume %.3f, mix %u, %u buffers\n",id,vi[0xB],au32(vi+0x18),rate,volume,mix,v->nq);}
        int n=0;for(;n<AF&&v->nq;n++){ABuffer*b=&v->q[0];u32 at=(u32)v->position;if(at>=b->frames)at=b->frames-1;u32 next=at+1;if(next>=b->frames)next=b->loop?0:at;float fraction=(float)(v->position-at);
          for(u32 ch=0;ch<b->channels;ch++){float value=b->pcm[at*b->channels+ch]+(b->pcm[next*b->channels+ch]-b->pcm[at*b->channels+ch])*fraction;float vv=dv? v0+dv*((float)n+0.5f)/AF : volume;value=abiquad(v,vi,ch,value)*vv;   /* build 33: per-sample envelope */ hot_note(id, value<0?-value:value);   /* build 31: the real voice id (was vi[0], the low byte only, plus a dead hot_note(0,0) call) */
            if(st){for(u32 k=ch;k<st->count;k+=b->channels){if(st->ids[k]>=ASD)continue;const ADest*d=&r->dest[st->ids[k]];if(!d->used||d->mix>=AM||!r->mix[d->mix].valid)continue;
                u32 dc=r->mix[d->mix].count>24?24:r->mix[d->mix].count;for(u32 dst=0;dst<dc;dst++){float gain=d->volume[dst];if(gain)r->samples[((size_t)d->mix*24+dst)*AF+n]+=value*gain;}}
              continue;}
            u32 resource=au32(vi+0x140+ch*4);const u8*res=resource<AR&&r->resource_valid[resource]?r->resources[resource]:NULL;
            for(u32 dst=0;dst<nc;dst++){float gain=res?af32(res+4+dst*4):(b->channels==1?1.f:dst==ch?1.f:0.f);if(gain)r->samples[((size_t)mix*24+dst)*AF+n]+=value*gain;}}
          v->position+=step;v->played_fraction+=step;u64 whole=(u64)v->played_fraction;v->played+=whole;v->played_fraction-=whole;
          while(v->nq&&v->position>=v->q[0].frames){u32 frames=v->q[0].frames;v->position-=frames;if(v->q[0].loop){if(v->position>=frames)v->position=fmod(v->position,frames);break;}
            /* EOS resets the reported sample position, not the PCM cursor.
               Preserve source-sample overshoot across resampling boundaries. */
            if(g_opt_audio_eos_sample_count&&v->q[0].eos){v->played=(u64)v->position;v->played_fraction=v->position-v->played;}
            apop(v);}
        }
        if(n<AF){ g_audio_starved++; v->starved=1; }   /* the voice ran out of queued sound partway through this 5 ms block */
      }
    }
    memcpy(status+i*16,&v->played,8);memcpy(status+i*16+8,&v->consumed,4);
  }
  if(g_audio_status_only) return;   /* no time passed: nothing mixed, nothing output */
  /* Route leaves towards the final mix in dependency order. Cycles and
     invalid destinations are ignored instead of recursively feeding audio. */
  u8 done[AM]={0};done[0]=1;
  for(int pass=0;pass<AM;pass++){int progressed=0;for(u32 id=1;id<AM;id++){AMix*m=&r->mix[id];if(done[id]||!m->valid||!m->used)continue;int child=0;for(u32 k=1;k<AM;k++)if(!done[k]&&r->mix[k].valid&&r->mix[k].used&&r->mix[k].dest==id){child=1;break;}if(child)continue;done[id]=1;progressed=1;aeffects(r,id);u32 dest=m->dest;if(dest>=AM||dest==id)continue;u32 dc=r->mix[dest].valid?r->mix[dest].count:2;
    for(u32 src=0;src<m->count;src++)for(u32 d=0;d<dc;d++){float gain=m->matrix[src][d]*m->volume;if(!isfinite(gain)||!gain)continue;float*s=r->samples+((size_t)id*24+src)*AF,*out=r->samples+((size_t)dest*24+d)*AF;for(int n=0;n<AF;n++)out[n]+=s[n]*gain;}}
    if(!progressed)break;}
  aeffects(r,0);
  if(o->u[3]==0){i16 pcm[AF*2];extern int g_opt_volume;float final_volume=(r->mix[0].valid?r->mix[0].volume:1)*(float)g_opt_volume*0.01f;   /* [Audio] volume, live */float peak=0;
    {static int checked;static FILE*csv;if(!checked){checked=1;const char*e=getenv("SWR_AUDIO_MIX_CSV");if(e&&*e){csv=fopen(e,"w");if(csv)fprintf(csv,"ns,tick,active,sink_count,input,source,rms,peak\n");}}
      if(csv&&r->ticks%40==0){for(u32 ch=0;ch<r->sink_count;ch++){u32 source=r->sink_inputs[ch];if(source>=24)continue;double sum=0;float peak=0;for(int n=0;n<AF;n++){float value=r->samples[(size_t)source*AF+n]*final_volume;sum+=(double)value*value;if(fabsf(value)>peak)peak=fabsf(value);}fprintf(csv,"%llu,%llu,%u,%u,%u,%u,%.8f,%.8f\n",(unsigned long long)plat_ns(),(unsigned long long)r->ticks,active,r->sink_count,ch,source,sqrt(sum/AF),peak);}fflush(csv);}}
    static float g_lim_env=-1.0f, g_lim_th=-1.0f, g_lim_rel=-1.0f, g_lim_wred=0.0f;
static u64 g_lim_said=0, g_lim_whit=0;
for(int n=0;n<AF;n++){float sl=astereo_sample(r,n,0,final_volume),sr=astereo_sample(r,n,1,final_volume);
  if(!isfinite(sl))sl=0;if(!isfinite(sr))sr=0;
  /* build 29: linked stereo peak limiter, ONE envelope per sample from max(|L|,|R|). Build 25's
     version kept one shared envelope and updated it twice per sample (once per channel), so the
     release ran at 2x its stated rate and L/R fed each other alternately. Threshold and release
     are tunable without a rebuild: SWR_LIMIT_TH (default 0.85), SWR_LIMIT_REL (default
     0.00003/sample ~ 0.7 s). Kill: SWR_NO_MASTER_LIMIT=1. */
  { if(g_lim_th<0){ const char* e=getenv("SWR_LIMIT_TH"); g_lim_th= e&&e[0]?atof(e):0.85f; const char* e2=getenv("SWR_LIMIT_REL"); g_lim_rel= e2&&e2[0]?atof(e2):0.00003f; if(!(g_lim_th>0.01f&&g_lim_th<1.0f))g_lim_th=0.85f; if(!(g_lim_rel>0))g_lim_rel=0.00003f; }
    if(!g_lim_off()){
      float aa=fabsf(sl),bb=fabsf(sr); if(bb>aa)aa=bb;
      if(aa>g_lim_env) g_lim_env=aa; else g_lim_env+=(aa-g_lim_env)*g_lim_rel;
      if(g_lim_env>g_lim_th){ float g2=g_lim_th/g_lim_env; sl*=g2; sr*=g2; g_lim_whit++;
        float db=20.0f*log10f(g2); if(-db>g_lim_wred) g_lim_wred=-db;
        if(g_lim_said<8){ g_lim_said++; LOG("audio: master limiter engaged, env %.2f gain %.2f (%.1f dB down; SWR_NO_MASTER_LIMIT=1 off, SWR_LIMIT_TH/REL tune)\n",g_lim_env,g2,-db); } } } }
  for(int ch=0;ch<2;ch++){ float sample= ch? sr: sl;
    float absolute=fabsf(sample);if(absolute>peak)peak=absolute;if(absolute>g_win_peak)g_win_peak=absolute;if(absolute>g_audio_side[ch])g_audio_side[ch]=absolute;if(sample>0.9999695f){sample=0.9999695f;g_audio_clipped++;}if(sample< -1){sample= -1;g_audio_clipped++;}pcm[n*2+ch]=(i16)lrintf(sample*32768);} }
    aoutput(pcm);acapture(pcm);if(r->ticks%1000==0){ g_hot_tick=r->ticks; { u32 b0=0,b1=0,b2=0; for(u32 q=0;q<AV;q++){ float a=g_hot_v[q]; if(a>=g_hot_v[b0]){b2=b1;b1=b0;b0=q;} else if(a>g_hot_v[b1]){b2=b1;b1=q;} else if(a>g_hot_v[b2]){b2=q;} } if(g_hot_v[b0]>0.5f) LOG("audio: hot voices: %u(%.2f) %u(%.2f) %u(%.2f)\n",b0,g_hot_v[b0],b1,g_hot_v[b1],b2,g_hot_v[b2]); for(u32 q=0;q<AV;q++) g_hot_v[q]=0; } LOG("audio: %u active voices, final mix volume %.3f, peak %.4f (window), left %.4f right %.4f, sink channels %u; since the last line %llu voice blocks ran out of sound early, %llu real gaps (a voice ran dry, then got more sound), %llu samples clipped, %llu voice reads clamped at 1.0, limiter limited %llu blocks, max reduction %.1f dB\n",active,final_volume,g_win_peak,g_audio_side[0],g_audio_side[1],r->sink_count,(unsigned long long)g_audio_starved,(unsigned long long)g_audio_gaps,(unsigned long long)g_audio_clipped,(unsigned long long)g_voice_clamped,(unsigned long long)g_lim_whit,g_lim_wred);g_audio_starved=0;g_audio_clipped=0;g_audio_gaps=0;g_voice_clamped=0;g_audio_side[0]=g_audio_side[1]=0;g_win_peak=0;g_lim_whit=0;g_lim_wred=0;}
  }r->ticks++;
}
