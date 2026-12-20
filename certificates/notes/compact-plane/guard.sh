#!/bin/bash
set -euo pipefail
exec > "$1" 2>&1
sha256sum -c guard.sha256
BIN=$(mktemp ./guard-bin.XXXXXXXX)
trap 'unlink "$BIN"' EXIT
bash guard-build.sh "$BIN"
echo "partition $3 $4"
sha256sum "$2"
python3 -B feed.py "$2" "$3" "$4" | "$BIN"
echo '== done'
