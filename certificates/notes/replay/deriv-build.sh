#!/bin/bash
set -eu
src=$(mktemp ./derivatives.XXXXXXXX)
trap 'unlink "$src"' EXIT
python3 -B forms.py > "$src"
g++ -std=c++17 -O3 -ffp-contract=off -fno-math-errno -march=x86-64-v3 -DFORMULAS="\"$src\"" derivative.cpp -o "$1"
