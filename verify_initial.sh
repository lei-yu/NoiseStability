#!/usr/bin/env bash
set -eu
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}"
flags=(-O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined)
parallel=()
if [[ "${OPENMP:-1}" == 1 ]]; then parallel=(-fopenmp); fi
function build_program(){
   "${CXX:-g++}" "${flags[@]}" "${parallel[@]}" "$1.cpp" -o "$dir/$1"
}
python3 certA.py
python3 kernel.py
build_program cubic
"$dir/cubic"
python3 certlow.py
for prog in middle upper; do
    build_program "$prog"
    "$dir/$prog"
done
python3 cert16.py
echo "Initial checks passed."
