#!/bin/bash
set -eu
exec > "$1" 2>&1
sha256sum -c core.sha256
BIN=$(mktemp ./checkcore.XXXXXXXX)
trap 'unlink "$BIN"' EXIT
bash build.sh core.cpp "$BIN"
"$BIN"
