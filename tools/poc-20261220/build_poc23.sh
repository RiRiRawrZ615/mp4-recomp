#!/bin/bash
# Build 23 POC driver: 21.2 + scan-backoff + wake cooldown + bhad gate + writer drain.
set -x
cd ~/Documents/AI_Output/Code/mp4stream || exit 1
echo "START $(date)"
git rev-parse HEAD

git checkout -B fix/poc-23 fix/scan-backoff || exit 2
python3 ~/Documents/AI_Output/Code/patch23.py || { echo PATCH23_FAIL; exit 5; }
git add runtime/gpu_gl.c
git commit -m "Build 23 POC: wake cooldown + shader-buffer scan gate + writer drain-at-exit (load-stutter POC)" || true
bash linux/setup_and_build_runtime.sh || { echo BUILD_FAIL; exit 6; }
cp bin/runtime_linux_x11 bin/runtime_poc23
md5sum bin/runtime_poc23
strings bin/runtime_poc23 | grep -c "SWR_WAKE_COOLDOWN_MS\|SWR_BHAD_GATE\|scan wake coalesced"

git checkout b11f13b || exit 4
echo "DONE $(date)"