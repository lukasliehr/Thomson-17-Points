#!/usr/bin/env bash
# Verify all cases conditional on the original archived reduction and second-diagonal supplement.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
if [ -x "$HOME/N16/env/py/bin/python" ]; then export PATH="$HOME/N16/env/py/bin:$PATH"; fi
d=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$d/.." && pwd)
n=${1:-12}
export N17_ROOT="$root"
python -B "$root/more/check.py"
python -B "$root/more/pairs.py" --check
bash "$d/anchored/replay.sh"
python -B "$d/work/check_tables.py"
python -B "$d/work/verify_constants.py"
python -B "$d/work/ledger.py" --check
work=$(mktemp -d "${SCRATCH:-$d}/check.XXXXXX")
cd "$work"
echo "Checker build directory $work"
export SRC="$root/bulk/screen"
bash "$d/work/build.sh"
python -B "$d/work/audit.py"
python -B "$d/work/verify_pilot.py" "$n"
python -B "$d/work/verify.py" "$d/work/complete" "$n"
echo 'Verified the remaining cases, conditional on the preceding reduction.'
