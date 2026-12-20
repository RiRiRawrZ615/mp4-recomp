#!/bin/sh
# Dev 23 POC (21.2 + scan backoff + wake cooldown + scan gate + writer drain).
# Kill switches: SWR_WAKE_COOLDOWN_MS=0 / SWR_BHAD_GATE=0 / SWR_SCAN_BACKOFF=0.
# Launch pattern fixed 2026-12-19 night: rename-into-place under the expected name
# (the runtime finds game code + data BY EXECUTABLE NAME), cp-to-temp + mv swap,
# running-session guard, held-backup recovery.
cd "$(dirname "$0")"
STABLE="./Metroid Prime 4 Beyond"
HELD="./Metroid Prime 4 Beyond.stable-held"
PAYLOAD="./Metroid Prime 4 Beyond.test23"
pgrep -f "Metroid Prime 4 Beyond [-]-play" >/dev/null 2>&1 && { echo "a game session is already running; quit it first"; exit 1; }
[ -f "$PAYLOAD" ] || { echo "dev 23: missing payload $PAYLOAD"; exit 1; }
[ -f "$HELD" ] && mv -f "$HELD" "$STABLE"
cp -f "$STABLE" "$HELD"
cp -f "$PAYLOAD" "$STABLE.new" && mv -f "$STABLE.new" "$STABLE"
trap '[ -f "$HELD" ] && mv -f "$HELD" "$STABLE"' EXIT
"$STABLE" --play