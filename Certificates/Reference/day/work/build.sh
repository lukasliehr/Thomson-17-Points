#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
src=${SRC:-../../bulk/screen}
sed -e 's/153/136/g' -e "s/K = 6, N = 18/K = 5, N = 17/" -e 's/120\.084467448/106.050404829/' "$src/simd.cpp" >simd17_5.cpp
sed -e 's/N=18,K=6/N=17,K=5/' "$src/choose.cpp" >>simd17_5.cpp
sed -e 's/grid = 32/grid = 64/' -e 's/-.00400/-.00190/' simd17_5.cpp >proposal64.cpp
for code in simd17_5 proposal64; do
    g++ -std=c++20 -Ofast -march=native -mprefer-vector-width=512 -funroll-loops -shared -fPIC "$code.cpp" -o "$code.so"
done
cp "$src"/{fast16.cpp,minimum16.cpp} .
python -B "$src/prepare.py" 17 5
