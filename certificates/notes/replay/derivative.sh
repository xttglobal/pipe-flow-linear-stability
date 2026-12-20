#!/bin/bash
set -euo pipefail
exec > "$1" 2>&1
sha256sum -c derivative.sha256
BIN=$(mktemp ./verify.XXXXXXXX)
trap 'unlink "$BIN"' EXIT
bash deriv-build.sh "$BIN"
"$BIN" controls
"$BIN" abdwlm
echo '== done'
