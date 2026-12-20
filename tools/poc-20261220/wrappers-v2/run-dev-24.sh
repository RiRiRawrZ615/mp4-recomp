#!/bin/sh
# Dev 24 audio POC (23 + near-wall ramp-gate narrowing, hold-event log, effect param dump).
# Kill switches: SWR_RAMP_GATE=0.55 / SWR_AUDIO_RAMP_HOLD=0 (plus 23's).
# Launch pattern fixed 2026-12-19 night: rename-into-place under the expected name
# (the runtime finds game code + data BY EXECUTABLE NAME), cp-to-temp + mv swap,
# running-session guard, held-backup recovery.
cd "$(dirname "$0")"
STABLE="./Metroid Prime 4 Beyond"
HELD="./Metroid Prime 4 Beyond.stable-held"
PAYLOAD="./Metroid Prime 4 Beyond.test24"
pgrep -f "Metroid Prime 4 Beyond [-]-play" >/dev/null 2>&1 && { echo "a game session is already running; quit it first"; exit 1; }
[ -f "$PAYLOAD" ] || { echo "dev 24: missing payload $PAYLOAD"; exit 1; }
[ -f "$HELD" ] && mv -f "$HELD" "$STABLE"
cp -f "$STABLE" "$HELD"
cp -f "$PAYLOAD" "$STABLE.new" && mv -f "$STABLE.new" "$STABLE"
trap '[ -f "$HELD" ] && mv -f "$HELD" "$STABLE"' EXIT
"$STABLE" --play