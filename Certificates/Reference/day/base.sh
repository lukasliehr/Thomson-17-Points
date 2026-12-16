#!/bin/bash
# Check the structural argument, the small and large end cases, and the 33-target cover.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
if [ -x "$HOME/N16/env/py/bin/python" ]; then export PATH="$HOME/N16/env/py/bin:$PATH"; fi
cd "$(dirname "$0")/.."
export N17_ROOT="$PWD"
n=${1:-12}
python -B candidate/upper.py
bash structure/replay.sh --coarse --short
python -B anchored/no_common/replay.py "$((n>4?4:n))"
python -B anchored/one_common/replay.py "$((n>3?3:n))"
python -B candidate/verify.py i180
python -B remaining/cover.py --check
python -B remaining/distance.py
bash day/anchored/replay.sh
python -B day/force/verify.py
bash bulk/replay.sh "$n"
echo 'Verified the reduction to the diagonal cases strictly between .40 and .65.'
