#!/bin/bash
# runE: build 21 (provisional compressed-texture settling) on the veil_test.csv trace,
# same capture frames and exit frame as runC so the two are directly comparable.
cd /home/amd/Games/MP4/MetroidPrime4Recomp || exit 1
chmod +x "Metroid Prime 4 Beyond"
echo "deployed md5: $(md5sum 'Metroid Prime 4 Beyond' | cut -d' ' -f1)"
mkdir -p veil_archive/runE
X=$(ls -t /run/user/1000/xauth_* 2>/dev/null | head -1)
DISPLAY=:0 XAUTHORITY="$X" XDG_RUNTIME_DIR=/run/user/1000 \
DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1000/bus WAYLAND_DISPLAY=wayland-0 \
SWR_TEST_SCRIPT="$PWD/veil_test.csv" \
SWR_TEST_CAPTURE_FRAMES=2600,2900,3200,3600,4000,4600,5200,6400,7800,8600 \
SWR_TEST_CAPTURE_PREFIX="$PWD/veil_archive/runE/vE" \
SWR_TEST_EXIT_FRAME=8700 \
./"Metroid Prime 4 Beyond" > veil_archive/runE/session.log 2>&1
echo "RUNE_EXIT=$?"