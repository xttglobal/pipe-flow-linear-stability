#!/bin/bash
# Arguments LOG, then one or more names of the recorded wall partitions.
set -euo pipefail
exec > "$1" 2>&1
shift
sha256sum -c wall.sha256
BIN=$(mktemp ./wp.XXXXXXXX)
trap 'unlink "$BIN"' EXIT
bash build.sh wall.cpp "$BIN"
for key in "$@"; do
 echo "== root $key"
 "$BIN" "$key"
done
echo '== complete'
