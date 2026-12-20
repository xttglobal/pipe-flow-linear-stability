#!/bin/bash
set -euo pipefail
exec > "$1" 2>&1
sha256sum -c zero.sha256
BIN=$(mktemp ./zero.XXXXXXXX)
trap 'unlink "$BIN"' EXIT
bash build.sh axisymmetric.cpp "$BIN"
"$BIN" ../n0-real/real.log
