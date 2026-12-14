#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
export PYTHONDONTWRITEBYTECODE=1
flags=(-std=gnu++17 -O3 -fsanitize=undefined -fno-sanitize-recover=undefined)
for f in pair_cert verifysh certann certplus certhighor; do python3 "$f.py";done
for f in uplenum bcert pos radial_small radial_tail;do
  "${CXX:-g++}" "${flags[@]}" "$f.cpp" -o "$d/$f"
done
"$d/uplenum" | "$d/bcert"
"$d/pos"
"$d/radial_small"
"$d/radial_tail"
python3 radial_check.py
echo "Auxiliary comparisons passed."
