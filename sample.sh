#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
out=$PWD/trial
mkdir "$out"
export TMPDIR="$out"
ln -s ../certificates/inputs "$out/inputs"
(
  cd certificates
  sha256sum -c --quiet SHA256SUMS
  find notes energy -type f \
    \( ! -name '*.log' -o -path 'energy/n*.log' -o -path 'notes/n0-real/*.log' \
       -o -path 'notes/contour/core/*.log' -o -path 'notes/contour/low/*.log' \
       -o -path 'notes/contour/joint/*.log' \) -print0 |
    LC_ALL=C sort -z | xargs -0 cp --parents -t "$out"
)
(cd "$out" && find energy notes -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum > sources.sha256)
bash finite-controls.sh "$out" > "$out/finite.log"
cd "$out/notes/wall-scalar"
python3 -B tiling.py 35 .01 10000 check/tiles.txt.gz > "$out/tiles.log"
status=0
python3 -B tiling.py --drop 3 1 .01 10000 check/tiles.txt.gz > "$out/drop.log" 2>&1 || status=$?
test "$status" = 2
test "$(grep -c ' HOLES 1$' "$out/drop.log")" = 1
test "$(grep -c '^  hole ' "$out/drop.log")" = 1
cd ../contour
bash identities.sh "$out/identities.log"
cd ../replay
bash build.sh axisymmetric.cpp "$out/zero"
"$out/zero" ../n0-real/real.log 10001 > "$out/zero.log"
bash build.sh core.cpp "$out/core"
"$out/core" 211 > "$out/core.log"
bash build.sh wall.cpp "$out/wall"
for key in neg-ray neg-cap pos-ray pos-cap cap1tight cap2 cap3 rayneg capneg caphigh capmid raylow rayhigh; do
  "$out/wall" "$key" 15001 >> "$out/wall.log"
done
bash deriv-build.sh "$out/derivative"
"$out/derivative" controls > "$out/derivative.log"
status=0
"$out/derivative" abdwlm 80 >> "$out/derivative.log" || status=$?
test "$status" = 2
awk '/^part / {roots[$1,$2,$3,$4,$5,$6,$7,$8]++; n++; if ($NF=="INCOMPLETE") incomplete++}
     END {exit !(n==83 && length(roots)==83 && incomplete>0)}' "$out/derivative.log"
cd ../compact-plane
bash direct.sh "$out/direct.log" 0 6000
bash guard.sh "$out/guard.log" ../../direct.log 0 6000
cd "$out/energy"
python3 -B check_energy.py piece --n 10 --boxes-dir . > "$out/energy.log"
status=0
python3 -B check_energy.py piece --n 10 --boxes-dir . --drop 0 > "$out/energy-drop.log" 2>&1 || status=$?
test "$status" = 1
python3 -B - "$out/energy-drop.log" <<'PY'
import json, pathlib, sys
r = json.loads(pathlib.Path(sys.argv[1]).read_text().splitlines()[-1])
if not (r['coverage_point'] is False and r['coverage_line'] is True and
        r['ok'] is False and r['fails'] == [] and len(r['problems']) == 1 and
        r['problems'][0].startswith('point intervals do not cover')):
    raise SystemExit('unexpected deletion result')
PY
echo 'Sample finished'
