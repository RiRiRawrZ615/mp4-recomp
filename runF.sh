#!/bin/bash
# runF: build 20 (the backup binary) on the SAME trace and machine state as runE,
# the A/B control: if runF matches runE's means, the E-vs-C difference is machine
# state (controller swap), not the build-21 change.
cd /home/amd/Games/MP4/MetroidPrime4Recomp || exit 1
cp -f "Metroid Prime 4 Beyond.bak_build20_dec13" b20_test
chmod +x b20_test
echo "runF md5: $(md5sum b20_test | cut -d' ' -f1)  (build 20 expected: 91dd4cff6aa5f2ed8e24d61d295cec36)"
mkdir -p veil_archive/runF
X=$(ls -t /run/user/1000/xauth_* 2>/dev/null | head -1)
DISPLAY=:0 XAUTHORITY="$X" XDG_RUNTIME_DIR=/run/user/1000 \
DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1000/bus WAYLAND_DISPLAY=wayland-0 \
SWR_TEST_SCRIPT="$PWD/veil_test.csv" \
SWR_TEST_CAPTURE_FRAMES=2600,2900,3200,3600,4000,4600,5200,6400,7800,8600 \
SWR_TEST_CAPTURE_PREFIX="$PWD/veil_archive/runF/vF" \
SWR_TEST_EXIT_FRAME=8700 \
./b20_test > veil_archive/runF/session.log 2>&1
echo "RUNF_EXIT=$?"
rm -f b20_test