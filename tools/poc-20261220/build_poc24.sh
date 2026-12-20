#!/bin/bash
# Build 24 POC driver: poc-23 + audio (ramp-gate narrowing + hold log + effect param dump).
set -x
cd ~/Documents/AI_Output/Code/mp4stream || exit 1
echo "START $(date)"
git rev-parse HEAD

git checkout -B fix/poc-24 fix/poc-23 || exit 2
python3 ~/Documents/AI_Output/Code/patch24.py || { echo PATCH24_FAIL; exit 5; }
git add runtime/audio.c
git commit -m "Build 24 POC: audio ramp-gate narrowing (near-wall attenuation), hold-event log, unmodelled-effect param dump" || true
bash linux/setup_and_build_runtime.sh || { echo BUILD_FAIL; exit 6; }
cp bin/runtime_linux_x11 bin/runtime_poc24
md5sum bin/runtime_poc24
strings bin/runtime_poc24 | grep -c "SWR_RAMP_GATE\|ramp hold: voice\|param bytes"

git checkout b11f13b || exit 4
echo "DONE $(date)"