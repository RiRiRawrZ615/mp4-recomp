#!/bin/sh
# Dev 23 POC (21.2 + scan backoff + wake cooldown + scan gate + writer drain).
# Kill switches: SWR_WAKE_COOLDOWN_MS=0 / SWR_BHAD_GATE=0 / SWR_SCAN_BACKOFF=0.
# Same shape as the main AppImage shortcut's runtime sync: payload goes under the
# EXACT name the runtime expects (it finds game code + data BY EXECUTABLE NAME;
# renamed binaries boot to first-time setup). Swap in, launch, restore on exit.
cd "$(dirname "$0")"
STABLE="./Metroid Prime 4 Beyond"
HELD="./Metroid Prime 4 Beyond.stable-held"
PAYLOAD="./Metroid Prime 4 Beyond.test23"
[ -f "$PAYLOAD" ] || { echo "dev 23: missing payload $PAYLOAD"; exit 1; }
[ -f "$HELD" ] && mv -f "$HELD" "$STABLE"
cp -f "$STABLE" "$HELD"
cp -f "$PAYLOAD" "$STABLE"
trap '[ -f "$HELD" ] && mv -f "$HELD" "$STABLE"' EXIT
"$STABLE" --play