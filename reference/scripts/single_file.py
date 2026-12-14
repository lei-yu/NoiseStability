"""Assemble the formal mathematics in one Lean file, retaining all proofs."""
import re, graphlib
from pathlib import Path
folder=Path('NoiseStability')
data={p.stem:p.read_text() for p in sorted(folder.glob("*.lean"))}
imports={n:re.findall(r'^import (\S+)',s,re.M) for n,s in data.items()}
external=sorted(set(q for qs in imports.values() for q in qs if not q.startswith('NoiseStability.')))
internal={n: [q.split('.')[1] for q in qs if q.startswith('NoiseStability.')] for n,qs in imports.items()}
out=['import '+s for s in external]
out.append('''
/-!
# Noise Stability on the Hypercube: Order 1/2

Single-file edition for Lean 4.19 and Mathlib v4.19.0.
The full-dimensional results theorem1 and theorem2 require Remaining.
For the exact scope, search for "structure Remaining", "half_iff_tsallis",
"sharpness_rho", and "theorem corollary3". Only Mathlib and Std are
imported. Do not import this file together with the modular edition.
-/
''')
for n in graphlib.TopologicalSorter(internal).static_order():
    body=re.sub(r'^import .*\n','',data[n],flags=re.M).strip()
    extra=len(re.findall(r'^noncomputable section$',body,re.M))-len(re.findall(r'^end$',body,re.M))
    assert extra in (0,1)
    out.append(f'\n/- Module {n} -/\nsection\n'+body+'\n'+'end\n'*(1+extra))
Path('NoiseStability_Half.lean').write_text('\n'.join(out))
