#!/bin/bash
set -eu
exec > "$1" 2>&1
sha256sum -c check/tile.sha256
for n in $(seq 1 35); do python3 tiling.py "$n" .01 10000 check/tiles.txt.gz; done
status=0
report=$(python3 tiling.py --drop 3 1 .01 10000 check/tiles.txt.gz) || status=$?
printf '%s\n' "$report"
test "$status" = 2
test "$(grep -c ' HOLES 1$' <<< "$report")" = 1
test "$(grep -c '^  hole ' <<< "$report")" = 1
echo '== done'
