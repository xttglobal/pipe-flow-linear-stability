#!/bin/bash
# Usage: bash check.sh LOG ORDER
set -euo pipefail
exec > "$1" 2>&1
sha256sum -c check.sha256
python3 -B check_energy.py piece --n "$2" --boxes-dir .
