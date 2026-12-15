"""Cross-check both supplied runs against the task list. No numerical proof is rerun here."""
import csv
import subprocess
import sys
from pathlib import Path
from collections import Counter

base = Path(__file__).resolve().parent
subprocess.run([sys.executable, str(base / "coverage.py"), str(base / "counts.tsv")], check=True)
with (base / "counts.tsv").open() as f:
    rows = list(csv.DictReader(f, delimiter="\t"))
expected = Counter((r["family"] + r["left"] + "_" + r["first_knot"], r["program"],
                    int(r["stop_before"]) - 1, int(r["outer_boxes"]), int(r["inner_evaluations"]))
                   for r in rows)
lines = (base / "results" / "full_splits.log").read_text().splitlines()
recorded = Counter()
for line in lines:
    fields = line.split()
    if len(fields) > 1 and fields[0] == 'PASS' and fields[1].startswith(('k', 'g')):
        assert fields[4] == 'boxes' and fields[10] == 'eval'
        recorded[(fields[1], fields[2], int(fields[3]), int(fields[5]), int(fields[11]))] += 1
assert lines[-1] == 'All split comparisons passed.'
assert recorded == expected, (expected - recorded, recorded - expected)
for fn, end in [('initial', 'Initial checks passed.'), ('auxiliary', 'Auxiliary comparisons passed.'),
                ('base_and_shape', 'Base and shape checks passed.')]:
    assert (base / 'results' / (fn + '.log')).read_text().splitlines()[-1] == end
print(f"Both supplied runs agree with all {len(rows)} rows, including the two evaluation counts.")
