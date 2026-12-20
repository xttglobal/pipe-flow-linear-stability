#!/bin/bash
set -eu
g++ -std=c++17 -O3 -march=x86-64-v3 -fno-math-errno -ffp-contract=off -I../../inputs/eigen3 "$1" -o "$2"
