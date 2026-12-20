#!/bin/bash
set -eu
exec > "$1" 2>&1
sha256sum -c identities.sha256
python3 -B identities.py
echo '== done'
