#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C
export CXX="${CXX:-g++}"
export RUN_DIR="$d"
cp split/*.txt "$d/"
cd "$d"
k=($(seq 70 10 320) 325)
g=(15 $(seq 500 500 7000))
python3 "$root/split/table.py" k*.txt g*.txt
python3 "$root/split/shape.py"
python3 "$root/split/guard.py" "${g[@]}"
python3 "$root/radial_tail.py" "${g[@]}"
for f in base lowbase; do
  "$CXX" -std=gnu++17 -O3 -fsanitize=undefined -fno-sanitize-recover=undefined "$root/split/$f.cpp" -o "$f"
done
./base "${k[@]}"
./lowbase "${g[@]}"
if [[ "${BASE_ONLY:-0}" == 1 ]];then echo "Base and shape checks passed.";exit 0;fi
for f in main kmix fast mix slope lift eff;do
  "$CXX" -std=gnu++17 -O3 -march=native -ffp-contract=off -fno-fast-math "$root/split/$f.cpp" -o "$f"
done
python3 "$root/coverage.py" "$root/counts.tsv"
function check_range(){
    local family=$1 lo=$2 hi=$3 a=$4 b=$5 prog=$6 tag
    tag="${family}${lo}_${a}"
    cd "$RUN_DIR" || exit 1
    if ! "./$prog" "$lo" "$hi" "$a" "$b" >"$tag.log" 2>&1;then
        echo "Failed $tag"; tail -10 "$tag.log"; exit 1
    fi
    if ! grep -q "^$((b-1)) boxes " "$tag.log"; then echo "Incomplete $tag";exit 1;fi
    echo "PASS $tag $prog $(tail -1 "$tag.log")"
}
export -f check_range
tail -n +2 "$root/counts.tsv" | cut -f1-6 | xargs -P "${JOBS:-4}" -n6 bash -c 'check_range "$@"' _
echo "All split comparisons passed."
