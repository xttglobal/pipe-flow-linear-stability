#!/bin/bash
# Deliberate non-finite inputs must stop each arithmetic test.
set -euo pipefail
out=$1
cd "$out/notes/replay"
cat > "$out/control.cpp" <<'CPP'
#include "finite.hpp"
#include <Eigen/Core>
int main(int argc, char **argv){
 if(argc!=2)return 2;
 double q=std::numeric_limits<double>::quiet_NaN();
 double inf=std::numeric_limits<double>::infinity();
 Eigen::Vector3d v(1,q,2);
 switch(argv[1][0]){
 case 'a':finite_max(1.,q);break;
 case 'b':finite_min(-inf,1.);break;
 case 'c':finite_max({1.,2.,q,3.});break;
 case 'd':finite_matrix(v);break;
 case 'e':finite_bound(inf);break;
 default:return 2;
 }
}
CPP
g++ -std=c++17 -O3 -march=x86-64-v3 -fno-math-errno -ffp-contract=off -I. -I../../inputs/eigen3 "$out/control.cpp" -o "$out/control"
for key in a b c d e; do
  status=0
  msg=$("$out/control" "$key" 2>&1) || status=$?
  test "$status" = 70 && test "$msg" = 'FAIL non-finite operand' || exit 1
  echo "$key rejected with exit $status"
done
cd ../wall-scalar
status=0
msg=$(python3 -B tiling.py 1 .01 inf check/tiles.txt.gz 2>&1) || status=$?
test "$status" = 1
grep -q '^ArithmeticError: non-finite scalar$' <<< "$msg"
echo 'infinite tiling endpoint rejected with exit 1'
cd "$out/energy"
status=0
msg=$(python3 -B -c 'from check_energy import finite, iv; finite(iv.mpf([0, "inf"]))' 2>&1) || status=$?
test "$status" = 1
grep -q '^ArithmeticError: non-finite interval endpoint$' <<< "$msg"
echo 'unbounded energy interval rejected with exit 1'
