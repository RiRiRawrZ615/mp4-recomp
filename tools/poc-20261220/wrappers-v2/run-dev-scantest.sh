#!/bin/sh
# Scan A/B: the in-place base binary (whatever the main AppImage shortcut last synced,
# i.e. the stable runtime) with scan diagnostics on: no wake-triggered full passes,
# every pass logged. No swap needed - the name is already correct. The recovery line
# heals a crash remnant; the guard refuses while a game is live.
cd "$(dirname "$0")"
STABLE="./Metroid Prime 4 Beyond"
HELD="./Metroid Prime 4 Beyond.stable-held"
pgrep -f "Metroid Prime 4 Beyond [-]-play" >/dev/null 2>&1 && { echo "a game session is already running; quit it first"; exit 1; }
[ -f "$HELD" ] && mv -f "$HELD" "$STABLE"
export SWR_NO_SCAN_WAKE=1
export SWR_TRACE_SCAN=1
"$STABLE" --play