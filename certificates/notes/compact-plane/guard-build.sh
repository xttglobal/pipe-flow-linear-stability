#!/bin/bash
set -eu
src=$(mktemp ./guard-src.XXXXXXXX)
trap 'unlink "$src"' EXIT
python3 -B guarded.py > "$src"
g++ -std=c++17 -O3 -ffp-contract=off -fno-math-errno -march=x86-64-v3 -I../../inputs/eigen3 -x c++ "$src" -o "$1"
