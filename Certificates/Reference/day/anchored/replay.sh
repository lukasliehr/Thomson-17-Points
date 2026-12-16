#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d .replay.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
nice -n 3 "${CXX:-g++}" -std=c++20 -O3 star.cpp -o "$work/star"
nice -n 3 "$work/star" > "$work/star.csv" 2> "$work/affine.csv"
cmp star.csv "$work/star.csv"
cmp affine.csv "$work/affine.csv"
nice -n 3 python3 -B star.py | tee "$work/star.log"
cmp star.log "$work/star.log"
