#!/usr/bin/env python3
"""Build 24 POC patch for mp4-recomp runtime/audio.c (stacks on fix/poc-23).

Audio work for Alex's 2026-12-19 report: 'volume levels are all over especially
when you're close to walls and the sound settings other than global do nothing'.

Evidence from the Dec-18/19 session log: first voice volume 0.237 (voice volumes
ARE read correctly, the multiply is not dead); 'effect type 6/2/3 is not modelled
(mix 0/2/3)' (the game runs effects the port ignores); underruns/drops climb with
load.

1. Ramp-hold gate narrowing (SWR_RAMP_GATE, default 0.30): vol_ramp_hold treats
   any ask below 55% of the established level as the game's pop-ladder re-base and
   holds the OLD loud level for up to 120 ms. The pop ladder re-bases to about 1/6
   (16.7%); real near-wall attenuation is a gradual move that stays above ~30%.
   The 55% gate was holding real attenuation and flickering it against the new
   level - the 'levels all over near walls' symptom. 30% still catches the ladder.
   SWR_RAMP_GATE=0.55 restores the old gate exactly.
2. Throttled hold-event log (5 s) so the next session captures what the holds do.
3. One-time params hex dump for each unmodelled effect type, to identify types
   2/3/6 (gain/occlusion/reverb?) from the 0xA0 param blob.

Every anchor asserted unique; any drift aborts with FATAL.
"""
import sys

p = "runtime/audio.c"
s = open(p, encoding="utf-8").read()
applied = []

def sub(old, new, tag):
    global s
    n = s.count(old)
    if n != 1:
        sys.exit("FATAL: %s anchor found %d times, expected 1" % (tag, n))
    s = s.replace(old, new)
    applied.append(tag)

# --- 1: configurable gate helper next to the existing env helper
sub(
'''static int g_ramp_hold_on(void){ static int c=-1; if(c<0){ const char*e=getenv("SWR_AUDIO_RAMP_HOLD"); c=e&&e[0]?(atoi(e)!=0):1; } return c; }''',
'''static int g_ramp_hold_on(void){ static int c=-1; if(c<0){ const char*e=getenv("SWR_AUDIO_RAMP_HOLD"); c=e&&e[0]?(atoi(e)!=0):1; } return c; }
/* Build 24: the pop-ladder gate. The ladder re-bases to about a sixth (16.7%); a 30% gate still catches it
   while letting gradual near-wall attenuation (occlusion, typically a move that stays above ~30% of the
   level) through unheld. The old 55% gate held real attenuation and flickered it against the new level.
   SWR_RAMP_GATE=0.55: the old gate exactly. */
static float g_ramp_gate(void){ static float c=-1; if(c<0){ const char*e=getenv("SWR_RAMP_GATE"); c=e&&e[0]?(float)atof(e):0.30f; } return c; }''',
"gate-helper")

# --- 2: narrowed trigger + throttled hold-event log
sub(
'''  } else if(ask<est*0.55f&&ask>est*0.05f&&est>1e-4f){
    ramp_hold_[id]=est; ramp_n_[id]=1; return est;
  }''',
'''  } else if(ask<est*g_ramp_gate()&&ask>est*0.05f&&est>1e-4f){
    ramp_hold_[id]=est; ramp_n_[id]=1;
    { static u64 lt; u64 nw=plat_ns(); if(nw-lt>5000000000ull){ lt=nw; LOG("audio: ramp hold: voice %u held at %.2f over an ask of %.2f (gate %.2f, SWR_RAMP_GATE=0.55 for the old gate)\\n",id,est,ask,g_ramp_gate()); } }
    return est;
  }''',
"hold-gate-and-log")

# --- 3: one-time params dump per unmodelled effect type
sub(
'''    else{static u32 warned;if(f->type<32&&!(warned&(1u<<f->type))){warned|=1u<<f->type;LOG("audio: effect type %u is not modelled (mix %u)\\n",f->type,mix);}}}''',
'''    else{static u32 warned;if(f->type<32&&!(warned&(1u<<f->type))){warned|=1u<<f->type;LOG("audio: effect type %u is not modelled (mix %u)\\n",f->type,mix);{char hx[100];u32 nn=0x20;for(u32 k=0;k<nn;k++)snprintf(hx+k*3,4,"%02x ",f->param[k]);hx[nn*3-1]=0;LOG("audio: effect type %u first %u param bytes: %s (enabled %u)\\n",f->type,nn,hx,(u32)f->enabled);}}}}''',
"effect-params-dump")

open(p, "w", encoding="utf-8").write(s)
print("PATCH24_OK:", ", ".join(applied))