#!/bin/bash
set -euo pipefail
rev=bc3b39870ecb690a623a3f49149a358b95c5781d
expected=5f6557d1aca6e959a4b955c55f2935261fd30de59c0c79e35bc6d5cbe1de22d1
dst="$(dirname "$0")/certificates/inputs/eigen3"
if (( $# )); then archive=$1
else
  archive=$(mktemp)
  trap 'unlink "$archive"' EXIT
  curl -fLsS "https://gitlab.com/libeigen/eigen/-/archive/$rev/eigen-$rev.tar.gz" -o "$archive"
fi
test "$(sha256sum < "$archive" | cut -d' ' -f1)" = "$expected"
mkdir -p "$dst"
tar -xzf "$archive" -C "$dst" --strip-components=1 "eigen-$rev/Eigen" "eigen-$rev/COPYING.MPL2"
