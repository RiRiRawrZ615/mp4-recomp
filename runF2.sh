#!/bin/bash
# runF2: build 20 control run under the EXPECTED executable name (the runtime finds the
# recompiled code by filename, so a renamed binary cannot load it). Swaps build 20 in,
# runs, and a trap restores build 21 even on failure.
cd /home/amd/Games/MP4/MetroidPrime4Recomp || exit 1
restore(){ [ -f b21_hold ] && mv -f b21_hold "Metroid Prime 4 Beyond" && echo RESTORED_B21; }
trap restore EXIT
mv -f "Metroid Prime 4 Beyond" b21_hold
cp -f "Metroid Prime 4 Beyond.bak_build20_dec13" "Metroid Prime 4 Beyond"
chmod +x "Metroid Prime 4 Beyond"
echo "runF2 md5: $(md5sum 'Metroid Prime 4 Beyond' | cut -d' ' -f1) (expect 91dd4cff6aa5f2ed8e24d61d295cec36)"
mkdir -p veil_archive/runF
X=$(ls -t /run/user/1000/xauth_* 2>/dev/null | head -1)
DISPLAY=:0 XAUTHORITY="$X" XDG_RUNTIME_DIR=/run/user/1000 \
DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1000/bus WAYLAND_DISPLAY=wayland-0 \
SWR_TEST_SCRIPT="$PWD/veil_test.csv" \
SWR_TEST_CAPTURE_FRAMES=2600,2900,3200,3600,4000,4600,5200,6400,7800,8600 \
SWR_TEST_CAPTURE_PREFIX="$PWD/veil_archive/runF/vF" \
SWR_TEST_EXIT_FRAME=8700 \
./"Metroid Prime 4 Beyond" > veil_archive/runF/session.log 2>&1
echo "RUNF2_EXIT=$?"