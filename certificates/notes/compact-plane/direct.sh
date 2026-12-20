#!/bin/bash
set -euo pipefail
exec > "$1" 2>&1
sha256sum -c direct.sha256
BIN=$(mktemp ./direct.XXXXXXXX)
trap 'unlink "$BIN"' EXIT
bash ../replay/build.sh direct.cpp "$BIN"
echo "partition $2 $3"
python3 -B input.py "$2" "$3" | "$BIN"
echo '== done'
