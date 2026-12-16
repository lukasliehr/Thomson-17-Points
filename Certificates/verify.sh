#!/usr/bin/env bash
# Stage the checked inputs in a private directory. The source checkout stays clean.
set -euo pipefail
cd "$(dirname "$0")"
case ${1:-} in
    --check-inputs) check_only=1 ;;
    *) check_only=0 ;;
esac
workers=${1:-18}
if (( $# > 1 )) || { (( !check_only )) && ! [[ $workers =~ ^[1-9][0-9]*$ ]]; }; then
    echo "Usage: bash Certificates/verify.sh [positive-worker-count | --check-inputs]" >&2
    exit 2
fi
sha256sum --quiet -c MANIFEST.sha256
work=$(mktemp -d "${TMPDIR:-/tmp}/thomson17.XXXXXXXX")
work=$(cd "$work" && pwd -P)
cleanup() {
    if [[ ${KEEP_REPLAY:-0} == 1 ]]; then
        printf 'Retained verification files in %s\n' "$work"
    else
        rm -rf -- "$work"
    fi
}
trap cleanup EXIT
# Reassemble the original relative paths used by the numerical and exact checkers.
cp -R Reference/. "$work/"
for item in Candidate:candidate Structure:structure Anchored:anchored Graphs:bulk \
            Diagonals:remaining SecondDiagonal:more Angles:day/anchored \
            Stationarity:day/force Trees:day/work; do
    cp -R "${item%:*}/." "$work/${item#*:}/"
done
mv "$work/day/work/ledger.txt" "$work/day/RESULTS.md"
mv "$work/inputs.sha256" "$work/MANIFEST.sha256"
cd "$work"
sha256sum --quiet -c MANIFEST.sha256
if (( check_only )); then
    echo 'PASS packaged and staged input checksums only.'
    exit 0
fi
unset GRAPH_STREAM SCRATCH STUDY_ROOT N17_ROOT
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
if [[ -n ${PYTHONOPTIMIZE:-} ]]; then
    echo 'Unset PYTHONOPTIMIZE to enable the required assertions.' >&2
    exit 2
fi
python -B -c 'import flint, gmpy2, numpy, sys; print("Python", sys.version.split()[0], "NumPy", numpy.__version__, "python-flint", flint.__version__, "gmpy2", gmpy2.__version__)'
bash day/verify_all.sh "$workers"
