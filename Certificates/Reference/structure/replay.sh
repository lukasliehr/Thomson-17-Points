#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d .replay.XXXXXX)
trap 'if [[ -f "$tmp/bern" ]]; then unlink "$tmp/bern"; fi; rmdir "$tmp"' EXIT
g++ -std=c++20 -O3 counts/ref/bern.cpp -o "$tmp/bern"
(cd separation && python -B check.py)
python -B cross/verify.py cross/N17-330.json "$tmp/bern"
python -B verify33.py "$tmp/bern" "$@"
python -B one_common.py
