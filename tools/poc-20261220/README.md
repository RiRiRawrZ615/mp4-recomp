# POC tooling, session of 2026-12-19 into 12-20 (mp4-recomp / Metroid Prime 4 Beyond recomp)

Session tooling committed so the test harness lives with the code it tested.
Runtime logs and frame captures stay machine-local by design (large, regenerated
per session); the interpreting writeup (ANALYSIS-20261219.md) is here.

## Files

- `patch23.py`, `patch24.py`, `patch25.py` - exact-anchor edit scripts applied to
  `runtime/gpu_gl.c` / `runtime/audio.c` on the mp4stream worktree (branch fix/poc-23/24/25).
  Every anchor is assert-guarded (count==1 or FATAL). Build 25's lesson: C backslash-n in
  anchors must be constructed as chr(92)+"n" and byte-diffed against the file before
  trusting; one anchor once carried a stray `t->levels` copied from the adjacent log line.
- `build_poc23.sh`, `build_poc24.sh`, `build_poc25.sh` - build drivers: checkout the POC
  branch, apply the patch, commit, `linux/setup_and_build_runtime.sh`, stash the binary
  as `bin/runtime_pocNN`, restore HEAD. Run on amd (the worktree host).
- `wrappers-v1/` - first-generation desktop launch wrappers (superseded; kept for the record).
- `wrappers-v2/` - CURRENT wrappers (run-dev-21.2/22/23/24/25 + run-dev-scantest). They
  rename the payload into place under the exact name `Metroid Prime 4 Beyond` because the
  runtime finds game code + data BY EXECUTABLE NAME (a renamed binary boots to the
  first-time-setup screen). Swap = cp-to-temp + mv (rename), never cp-over, so a live
  session's mapped inode is safe; a running-session guard refuses concurrent launches;
  `.stable-held` keeps the stable binary and is restored by an EXIT trap, with a
  recovery line that heals crash remnants on the next launch.
- `ANALYSIS-20261219.md` - the session's evidence writeup (scan-pass costs, wake storms,
  texture-upload stalls, audio ramp holds, effect param dumps, build-by-build verdicts).

## Verified outcomes (ears + logs, not hope)

- Build 24 (scan backoff + wake cooldown + shader-buffer gate + writer drain + audio
  ramp-gate narrowing): VERIFIED load-time improvement, "still hitchy but not as bad"
  (RiRi, 2026-12-20). Standing play build and fallback.
- Build 25 (slow-recheck class + scan cap + hot-voice logger + master limiter): REGRESSED
  hitches (background full-hash re-checks on the GPU thread: change-checks 0.21 ms/frame
  vs 0.00-0.01 baseline) and the scan cap did not bite (passes read 1932 MB vs the 512 MB
  cap). Did not fix partial-Samus. Discarded as a play build; kept in git as the autopsy.
- Replay harness (veil_archive runA-runG): DEAD. Desyncs on every use because the save
  mutates per session. Manual play + logs is the only verification referee.

## Kill switches

| build | var | effect |
|---|---|---|
| 22+ | SWR_SCAN_BACKOFF=0 | old fixed %12 full-pass cadence |
| 23+ | SWR_WAKE_COOLDOWN_MS=0 | wake-triggered full passes immediate again |
| 23+ | SWR_BHAD_GATE=0 | shader-holding buffers re-read unconditionally |
| 24 | SWR_RAMP_GATE=0.55 | old 55% pop-ladder gate |
| 24 | SWR_AUDIO_RAMP_HOLD=0 | no ramp holds at all |
| 25 | SWR_PROV_SLOW_S=0 | build 21 graduation (no slow class) |
| 25 | SWR_SCAN_CAP_MB=0 | unlimited per-pass scan reads |
| 25 | SWR_NO_MASTER_LIMIT=1 | master limiter off |
| all | SWR_NO_PROVISIONAL=1 | whole provisional class off |

## Rebuilding

On amd: `cd ~/Documents/AI_Output/Code/mp4stream`, checkout the branch, apply the patch
script from this folder, `bash linux/setup_and_build_runtime.sh`. Deploy to nvidia by
scp'ing `bin/runtime_linux_x11` into the game dir as `Metroid Prime 4 Beyond.testNN`
and launching through the matching wrapper.