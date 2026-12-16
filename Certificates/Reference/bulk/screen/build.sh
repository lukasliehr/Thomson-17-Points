set -eu
g++ -O3 -march=native -std=c++20 -shared -fPIC match.cpp -o match.so
for DEG in 5 6; do
  sed -e 's/153/136/g' -e "s/K = 6, N = 18/K = $DEG, N = 17/" -e 's/120\.084467448/106.050404829/' simd.cpp >simd17_$DEG.cpp
  sed -e "s/N=18,K=6/N=17,K=$DEG/" choose.cpp >>simd17_$DEG.cpp
  g++ -Ofast -march=native -mprefer-vector-width=512 -funroll-loops -std=c++20 -shared -fPIC simd17_$DEG.cpp -o simd17_$DEG.so
done
# Compile integer verifier separately, without fast-math.
python -B prepare.py 17 5
python -B prepare.py 17 6
