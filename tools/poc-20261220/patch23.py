#!/usr/bin/env python3
"""Build 23 POC patch for mp4-recomp runtime/gpu_gl.c.

Stacks on fix/scan-backoff (commit 809724e). Three changes, all env-killable:

1. Wake cooldown (SWR_WAKE_COOLDOWN_MS, default 20000, 0 = old behavior):
   wake-triggered full passes get rate-limited; the wake flag survives the
   cooldown so expiry still answers it once. Cutscene area-loads previously
   fired immediate GB-scale full passes repeatedly (log: 11 misses/48 s).

2. Shader-buffer scan gate (SWR_BHAD_GATE=0 restores old behavior): changed
   passes skip shader-holding buffers whose addr/size/fingerprint are
   unchanged, instead of re-reading them fully every pass. Shaders genuinely
   rewritten in place are still caught by the wake -> full-pass safety net.

3. Writer drain at exit (atexit, 3 s deadline): the Eden cache_writer property
   "a record is never left out for that" applied at shutdown; queued pack/binary
   tail entries are no longer lost when the game quits.

Every anchor is asserted unique; any drift aborts with FATAL.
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

# --- 1+2: scan loop head: cooldown state + wcool term in `full`
sub(
'''  int backoff=getenv("SWR_SCAN_BACKOFF")==NULL;
  u32 full_every=12, zero_streak=0; long next_full=10;
  for(int pass=0;;pass++){
    int full= all || woke || pass<10 || (backoff? (long)pass>=next_full : pass%12==0);''',
'''  int backoff=getenv("SWR_SCAN_BACKOFF")==NULL;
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
    int full= all || (woke && !wcool) || pass<10 || (backoff? (long)pass>=next_full : pass%12==0);''',
"scan-loop-head")

# --- 2: skip condition drops the unconditional !b_had re-read (gated)
sub(
'''      if(!full && !b_had[h] && b_addr[h]==a && b_size[h]==n && b_fp[h]==fp){ skipped+=n; continue; }''',
'''      if(!full && b_addr[h]==a && b_size[h]==n && b_fp[h]==fp && (bhad_gate || !b_had[h])){ skipped+=n; continue; }''',
"bhad-gate")

# --- 3a: stamp the cooldown start after a wake-triggered full pass
sub(
'''      next_full=(long)pass+full_every; }
    woke=0;''',
'''      next_full=(long)pass+full_every; }
    if(full && woke) last_wake_full=plat_ns();   /* wake cooldown starts now (build 23) */
    woke=0;''',
"cooldown-stamp")

# --- 1b: sleep loop keeps the wake during cooldown instead of forcing an immediate pass
sub(
'''      while(plat_ns()<until){ if(__atomic_exchange_n(&g_mp_wake,0,__ATOMIC_ACQ_REL)){ woke=1; break; } plat_sleep_ns(20000000); } } }''',
'''      while(plat_ns()<until){ if(__atomic_exchange_n(&g_mp_wake,0,__ATOMIC_ACQ_REL)){ if(wake_cd_ns && last_wake_full && plat_ns()-last_wake_full<wake_cd_ns){ __atomic_store_n(&g_mp_wake,1,__ATOMIC_RELAXED); { static u32 sup; if(++sup<=5 || sup%50==0) LOG("shaders: scan wake coalesced (%u so far, %llu ms cooldown)\\n",sup,(unsigned long long)(wake_cd_ns/1000000ull)); } } else { woke=1; break; } } plat_sleep_ns(20000000); } } }''',
"wake-cooldown-sleep")

# --- 3b: drain queued writer jobs at exit (Eden CacheWriter::Drain property)
sub(
'''static void aw_write(const char* path, const void* d, size_t n, int append){
  if(!g_aw_on){ pm_init(&g_aw_m); g_aw_on= plat_thread(aw_thread,NULL,256*1024)? -1 : 1; }''',
'''/* "A record is never left out for that" (Eden shader_cache_v2 cache_writer), at exit: whatever the
   writer thread still holds is written synchronously here, with a 3 s deadline so quit can't hang.
   Jobs are taken under the same lock, so nothing is written twice. Build 23 POC. */
static void aw_drain_exit(void){ u64 dl=plat_ns()+3000000000ull;
  for(;;){ pm_lock(&g_aw_m); AwJob* j=g_aw_head; if(j){ g_aw_head=j->next; if(!g_aw_head) g_aw_tail=NULL; } pm_unlock(&g_aw_m);
    if(!j){ if(plat_ns()>dl) break; plat_sleep_ns(1000000); continue; }
    FILE* f=fopen(j->path,j->append? "ab" : "wb"); if(f){ fwrite(j->data,1,j->n,f); fclose(f); } free(j->data); free(j);
    if(plat_ns()>dl) break; } }
static void aw_write(const char* path, const void* d, size_t n, int append){
  if(!g_aw_on){ pm_init(&g_aw_m); g_aw_on= plat_thread(aw_thread,NULL,256*1024)? -1 : 1; if(g_aw_on==1) atexit(aw_drain_exit); }''',
"writer-drain")

open(p, "w", encoding="utf-8").write(s)
print("PATCH23_OK:", ", ".join(applied))