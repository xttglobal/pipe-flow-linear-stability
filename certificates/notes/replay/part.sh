#!/bin/bash
# LOG ROOT PART COUNT. Visit every leaf whose zero-based number is PART modulo COUNT.
set -euo pipefail
exec > "$1" 2>&1
sha256sum -c part.sha256
BIN=$(mktemp ./wp.XXXXXXXX)
trap 'unlink "$BIN"' EXIT
bash build.sh wall.cpp "$BIN"
"$BIN" "$2" 1 "$3" "$4"
echo '== complete'
