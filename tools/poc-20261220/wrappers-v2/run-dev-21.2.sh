#!/bin/sh
# Dev 21.2 test build (21.2 = replay-cap fix + BPTC diag opt-in).
# Launch pattern fixed 2026-12-19 night: the runtime finds game code + data BY EXECUTABLE
# NAME, so the payload is renamed into place under the exact expected name. Swap = cp to
# temp + mv (rename), never cp-over, so a still-running session's mapped inode is safe;
# the guard refuses while a game is live (held-backup would capture the wrong build).
cd "$(dirname "$0")"
STABLE="./Metroid Prime 4 Beyond"
HELD="./Metroid Prime 4 Beyond.stable-held"
PAYLOAD="./Metroid Prime 4 Beyond.stable-21.2"
pgrep -f "Metroid Prime 4 Beyond [-]-play" >/dev/null 2>&1 && { echo "a game session is already running; quit it first"; exit 1; }
[ -f "$PAYLOAD" ] || { echo "dev 21.2: missing payload $PAYLOAD"; exit 1; }
[ -f "$HELD" ] && mv -f "$HELD" "$STABLE"
cp -f "$STABLE" "$HELD"
cp -f "$PAYLOAD" "$STABLE.new" && mv -f "$STABLE.new" "$STABLE"
trap '[ -f "$HELD" ] && mv -f "$HELD" "$STABLE"' EXIT
"$STABLE" --play