#!/bin/sh
# Dev 21.2 test build (21.2 = replay-cap fix + BPTC diag opt-in).
# NOT the stable: the stable is the main "Metroid Prime 4 Beyond" AppImage shortcut, untouched.
# Same shape as that shortcut's runtime sync: put the payload under the EXACT name the
# runtime expects, because the runtime finds the game code + data BY EXECUTABLE NAME
# (a renamed binary boots to first-time setup). Swap in, launch, restore the held
# binary on exit. Crash remnant from an earlier session is healed by the recovery line.
cd "$(dirname "$0")"
STABLE="./Metroid Prime 4 Beyond"
HELD="./Metroid Prime 4 Beyond.stable-held"
PAYLOAD="./Metroid Prime 4 Beyond.stable-21.2"
[ -f "$PAYLOAD" ] || { echo "dev 21.2: missing payload $PAYLOAD"; exit 1; }
[ -f "$HELD" ] && mv -f "$HELD" "$STABLE"
cp -f "$STABLE" "$HELD"
cp -f "$PAYLOAD" "$STABLE"
trap '[ -f "$HELD" ] && mv -f "$HELD" "$STABLE"' EXIT
"$STABLE" --play