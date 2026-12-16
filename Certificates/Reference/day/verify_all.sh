#!/usr/bin/env bash
# Run only from a complete, extracted release on a host with the required toolchain.
set -euo pipefail
cd "$(dirname "$0")/.."
n=${1:-12}
test "$n" -gt 0
test -d day/work/complete
if [[ -f MANIFEST.sha256 ]]; then sha256sum --quiet -c MANIFEST.sha256; fi
python3 -B day/rings.py
python3 -B day/hull.py
bash day/base.sh "$n"
bash day/check.sh "$n"
echo 'PASS Thomson 17 finite checks. The analytic arguments are in the accompanying proof.'
