#!/usr/bin/env bash
# Run in a fresh copy. The compiled tools and graph streams stay in the scratch directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
workers=${1:-8}
test "$workers" -ge 1
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
work=$(mktemp -d "${SCRATCH:-$here}/replay.XXXXXXXX")
echo "Replay scratch directory $work"
mkdir "$work"/{special,maps,screen}
cp -r "$root/structure/counts" "$work/"
cp "$here"/special/{h3.json,h5.json,h6.json,tables.py,verify_hist.py} "$work/special/"
cp "$here"/maps/{tri.cpp,erase.cpp,prices.h} "$work/maps/"
cp "$here"/screen/{*.py,*.cpp,*.sh,graph.json,targets.json,reduced?.g6,last?.g6,pipeline.sha256} "$work/screen/"
cd "$work"
(
  cd special
  g++ -O3 -std=c++20 ../counts/ref/bern.cpp -o bern
  python -B tables.py ./bern tables.txt h3.json h5.json h6.json
  cmp tables.txt "$here/special/tables.txt"
  cd ../screen
  python -B curves.py ../special/bern ../special/h3.json q3.txt 100
) > "$work/shares.log" 2>&1 & sharepid=$!
(
  cd maps
  g++ -O3 -march=native -std=c++20 tri.cpp -o tri
  g++ -O3 -march=native -fopenmp -std=c++20 erase.cpp -o erase
  ./tri
) > "$work/tri.log" 2>&1 & tripid=$!
if [[ -n ${GRAPH_STREAM:-} ]]; then
  file=$GRAPH_STREAM
else
  cp "$here/maps/plantri58.tar.gz" .
  echo 'e78a944116fec9f2c9f5e484206276cc2b0043bae803e9815f4b2683614629b8  plantri58.tar.gz' | sha256sum -c
  tar xzf plantri58.tar.gz
  gcc -O3 -march=native -DMAXN=20 -DPLUGIN="$root/structure/geometry/full17.c" plantri58/plantri.c -o p17
  file=$work/full17.g6
  ./p17 -pc3m4f5 -e39:45 -g 17 > "$file" 2> regenerated.log
fi
echo "6f00ac6a697005920e51e8671ce5e419a511e1f6784019835ad1c208a18688b0  $file" | sha256sum -c
cd screen
g++ -O3 -march=native -std=c++20 filter.cpp -o filter
g++ -O3 -march=native -std=c++20 -shared -fPIC spectral.cpp -llapack -lblas -o rank.so
bash build.sh
python -B prepare.py 17 5 fast
python -B prepare.py 17 6 fast
wait "$sharepid"
wait "$tripid"
cat ../shares.log ../tri.log
./filter ../special/tables.txt data 8 < "$file"
sha256sum -c pipeline.sha256
(cd ../maps && ./erase "$workers" ../screen)
python -B rank.py q3.txt data rank 16 "$workers" 0
python -B price.py rank top "$workers"
python -B route.py "$workers"
echo 'PASS graph coverage and energy reduction. The 33 forwarded targets still need the diagonal argument.'
python -B "$root/remaining/upper.py" "$workers"
