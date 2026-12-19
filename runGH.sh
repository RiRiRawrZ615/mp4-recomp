#!/bin/bash
# runGH.sh NAME [DRAWWAIT]: harness replay with optional SWR_DRAW_WAIT_MS, to A/B the
# shader-not-ready skip behavior (pop-in) against a small per-frame wait budget.
N=$1; DW=$2; CF=$3
cd /home/amd/Games/MP4/MetroidPrime4Recomp || exit 1
mkdir -p veil_archive/$N
# the env-assignment prefix trick does not survive expansion (parsed after expansion), so export for real
[ -n "$DW" ] && export SWR_DRAW_WAIT_MS="$DW"
X=$(ls -t /run/user/1000/xauth_* 2>/dev/null | head -1)
DISPLAY=:0 XAUTHORITY="$X" XDG_RUNTIME_DIR=/run/user/1000 \
DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1000/bus WAYLAND_DISPLAY=wayland-0 \
SWR_TEST_SCRIPT="$PWD/veil_test.csv" \
SWR_TEST_CAPTURE_FRAMES=${CF:-2600,2900,3200,3600,4000,4600,5200,6400,7800,8600} \
SWR_TEST_CAPTURE_PREFIX="$PWD/veil_archive/$N/v$N" \
SWR_TEST_EXIT_FRAME=8700 \
./"Metroid Prime 4 Beyond" > veil_archive/$N/session.log 2>&1
echo "RUNGH_${N}_EXIT=$?"