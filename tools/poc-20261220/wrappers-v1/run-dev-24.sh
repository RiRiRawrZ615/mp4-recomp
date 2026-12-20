#!/bin/sh
# Dev 24 audio POC (23 + near-wall ramp-gate narrowing, hold-event log, effect param dump).
# Kill switches: SWR_RAMP_GATE=0.55 / SWR_AUDIO_RAMP_HOLD=0 (plus 23's).
# Same shape as the main AppImage shortcut's runtime sync: payload goes under the
# EXACT name the runtime expects (it finds game code + data BY EXECUTABLE NAME;
# renamed binaries boot to first-time setup). Swap in, launch, restore on exit.
cd "$(dirname "$0")"
STABLE="./Metroid Prime 4 Beyond"
HELD="./Metroid Prime 4 Beyond.stable-held"
PAYLOAD="./Metroid Prime 4 Beyond.test24"
[ -f "$PAYLOAD" ] || { echo "dev 24: missing payload $PAYLOAD"; exit 1; }
[ -f "$HELD" ] && mv -f "$HELD" "$STABLE"
cp -f "$STABLE" "$HELD"
cp -f "$PAYLOAD" "$STABLE"
trap '[ -f "$HELD" ] && mv -f "$HELD" "$STABLE"' EXIT
"$STABLE" --play