#!/usr/bin/env python3
"""Build 25 POC patch for mp4-recomp runtime/gpu_gl.c (stacks on fix/poc-24).

The consistent-duration partial-Samus heal (RiRi 2026-12-19: 'its consistent and
always the same amount of time') is the signature of the BACKOFF path's fixed
re-check cadence: build 21's provisional class graduates a texture after two
identical hashes (t->prov=0), and graduated compressed textures fall to the
sampled-hash backoff (8 bytes per 4 KB, stable>=40 regime, next_check +20
frames). A staged guest write (the game fills Samus's textures in stages) that
lands outside the sampled window is invisible until luck or the next full cycle.

Fix, modeled on the lichii/Eden texture_cache philosophy (dirty_layers.h and
pending_download.h track writes explicitly because their emulator owns the
memory): the port cannot mark guest CPU writes, so the honest analogue is to
keep verifying with FULL hashes on a slow cadence until stability is proven over
a long window, then retire. Concretely:

- settled provisional (prov==1) textures now enter prov==2, a slow FULL-hash
  re-check class (cadence SWR_PROV_SLOW_S seconds, default 5; frames = s*60).
- a prov==2 texture that changes goes back to prov==1 (fast settling) and
  refreshes as before.
- a prov==2 texture retires to prov==0 (normal checking) only after 24 slow
  re-checks with no change (~2 min at the default cadence).
- SWR_PROV_SLOW_S=0 restores build 21's graduation exactly.
- the settled/refreshed log caps (12/session) are raised to 64/24 so a session
  log shows the truth instead of a capped sample (the quiet boot in the
  2026-12-19 log was partly this cap).

Anchors asserted unique; any drift aborts with FATAL.
"""
import sys

p = "runtime/gpu_gl.c"
s = open(p, encoding="utf-8").read()
applied = []

def sub(old, new, tag):
    global s
    n = s.count(old)
    if n != 1:
        sys.exit("FATAL: %s anchor found %d times, expected 1" % (tag, n))
    s = s.replace(old, new)
    applied.append(tag)

# --- struct: slow-class counter
sub(
"u32 prov_stable; u8 prov;",
"u32 prov_stable; u8 prov; u32 prov_slow_n;",
"struct-field")

# --- env helper next to the provisional kill switch
sub(
'static int getenv_cached_prov(void){ static int v=-1; if(v<0) v=getenv("SWR_NO_PROVISIONAL")!=NULL; return v; }',
'''static int getenv_cached_prov(void){ static int v=-1; if(v<0) v=getenv("SWR_NO_PROVISIONAL")!=NULL; return v; }
/* build 25: slow full-hash re-check cadence for settled provisional textures, in frames. SWR_PROV_SLOW_S=0: build 21 graduation */
static u32 getenv_prov_slow_frames(void){ static int v=-1; if(v<0){ const char* e=getenv("SWR_PROV_SLOW_S"); int sec=e&&e[0]? atoi(e) : 5; v=sec>0? sec*60 : 0; } return (u32)v; }''',
"env-helper")

# --- a slow-class texture that changed goes back to fast settling
sub(
"          if(hh!=t->hash){ t->hash=hh; t->prov_stable=0; t->dyn_refreshes++; tex_upload(t); t->stable=0;",
"          if(hh!=t->hash){ t->hash=hh; t->prov_stable=0; if(t->prov==2) t->prov=1; t->dyn_refreshes++; tex_upload(t); t->stable=0;",
"change-branch")

# --- graduation becomes settle-into-slow-class; slow class retires after 24 clean checks
sub(
'''          else if(++t->prov_stable>=2){ t->prov=0;
            static int prov_said3; if(prov_said3<12){ prov_said3++; LOG("gpu: provisional texture %ux%u at %llx: bytes settled after %u refresh(es), normal checking resumes\\n",t->w,t->h,t->levels,(unsigned long long)t->gva,t->dyn_refreshes); } } }''',
'''          else { if(t->prov==2){ if(++t->prov_slow_n>=24){ t->prov=0;
                 static int prov_said5; if(prov_said5<12){ prov_said5++; LOG("gpu: provisional texture %ux%u at %llx: retired to normal checking after %u slow re-checks with no change\\n",t->w,t->h,(unsigned long long)t->gva,t->prov_slow_n); } }
               else t->next_check=g_frame+getenv_prov_slow_frames(); }
             else if(++t->prov_stable>=2){ u32 slowf=getenv_prov_slow_frames();
               if(slowf){ t->prov=2; t->prov_slow_n=0; t->next_check=g_frame+slowf;
                 static int prov_said4; if(prov_said4<24){ prov_said4++; LOG("gpu: provisional texture %ux%u at %llx: bytes settled after %u refresh(es), slow re-check every %u frames (SWR_PROV_SLOW_S=0: old graduation)\\n",t->w,t->h,(unsigned long long)t->gva,t->dyn_refreshes,slowf); } }
               else { t->prov=0;
                 static int prov_said3; if(prov_said3<64){ prov_said3++; LOG("gpu: provisional texture %ux%u at %llx: bytes settled after %u refresh(es), normal checking resumes\\n",t->w,t->h,t->levels,(unsigned long long)t->gva,t->dyn_refreshes); } } } } }''',
"graduation")

# --- log caps: show the truth
sub(
"static int prov_said2; if(prov_said2<12){",
"static int prov_said2; if(prov_said2<64){",
"log-cap")

open(p, "w", encoding="utf-8").write(s)
print("PATCH25_OK:", ", ".join(applied))