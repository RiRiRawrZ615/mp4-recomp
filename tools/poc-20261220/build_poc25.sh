#!/bin/bash
# Build 25 POC driver: poc-24 + slow-recheck provisional class (Samus fix).
set -x
cd ~/Documents/AI_Output/Code/mp4stream || exit 1
echo "START $(date)"
git rev-parse HEAD

git checkout -B fix/poc-25 fix/poc-24 || exit 2
python3 ~/Documents/AI_Output/Code/patch25.py || { echo PATCH25_FAIL; exit 5; }
git add runtime/gpu_gl.c
git commit -m "Build 25 POC: settled provisional textures enter a slow full-hash re-check class instead of blind sampled backoff (consistent-duration partial-Samus fix); log caps raised" || true
bash linux/setup_and_build_runtime.sh || { echo BUILD_FAIL; exit 6; }
cp bin/runtime_linux_x11 bin/runtime_poc25
md5sum bin/runtime_poc25
strings bin/runtime_poc25 | grep -c "SWR_PROV_SLOW_S\|slow re-check\|retired to normal checking"

git checkout b11f13b || exit 4
echo "DONE $(date)"