#!/bin/sh
# Dev 25 POC (24 + slow full-hash re-check class for settled provisional textures:
# the consistent-duration partial-Samus heal fix). Kill switches: SWR_PROV_SLOW_S=0
# (old graduation), plus 24's and 23's.
# Launch pattern fixed 2026-12-19 night: rename-into-place under the expected name
# (the runtime finds game code + data BY EXECUTABLE NAME), cp-to-temp + mv swap,
# running-session guard, held-backup recovery.
cd "$(dirname "$0")"
STABLE="./Metroid Prime 4 Beyond"
HELD="./Metroid Prime 4 Beyond.stable-held"
PAYLOAD="./Metroid Prime 4 Beyond.test25"
pgrep -f "Metroid Prime 4 Beyond [-]-play" >/dev/null 2>&1 && { echo "a game session is already running; quit it first"; exit 1; }
[ -f "$PAYLOAD" ] || { echo "dev 25: missing payload $PAYLOAD"; exit 1; }
[ -f "$HELD" ] && mv -f "$HELD" "$STABLE"
cp -f "$STABLE" "$HELD"
cp -f "$PAYLOAD" "$STABLE.new" && mv -f "$STABLE.new" "$STABLE"
trap '[ -f "$HELD" ] && mv -f "$HELD" "$STABLE"' EXIT
"$STABLE" --play