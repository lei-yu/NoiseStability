# Noise Stability on the Hypercube: Order 1/2

**Lei Yu · Nankai University**

This repository contains the Python and C++ programs, numerical tables and reference results for the 22 computer-assisted comparisons in Appendix B of *Noise Stability on the Hypercube: Order 1/2*. For a balanced Boolean function on the discrete hypercube and $0\le \rho\le 1$, the main inequality is

$$
\mathbb E\sqrt{T_\rho f}\;\ge\;\frac{\sqrt{1+\sqrt{1-\rho^2}}}{2}.
$$

The programs verify the computational steps. The analytic arguments and the derivation of the main results are in the paper.

## Getting started

Run the commands from the repository root on **Linux x86-64**. Install Bash, GNU coreutils, GNU xargs, Python 3.10 or newer, and GNU C++17 with libstdc++, 128-bit integers, OpenMP and the undefined behavior sanitizer. On a Mac, use an x86-64 Linux environment to reproduce the reference configuration.

The [reference environment](results/environment.txt) used Python 3.12.16 and GCC 14.2.0. With Python 3.12, install the reference Python packages as follows.

```bash
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install numpy==2.3.5 sympy==1.14.0
python3 verify_env.py
```

### Quick checks

```bash
sha256sum -c SHA256SUMS
python3 check_logs.py
python3 audit_identities.py
```

These commands check the distributed files, cross-check both reference logs against the 56 tasks, and verify the exact identities and all 42 spline tables. The log checker invokes [coverage.py](coverage.py). The quick checks do not rerun the universal split comparisons.

### Full verification

```bash
unset BASE_ONLY PYTHONOPTIMIZE
bash verify.sh
```

Keep assertions enabled in Python and C++. The script stops on failure. A successful run ends with **All checks passed.** All computations run locally after the dependencies are installed. To save a fresh transcript with fewer parallel workers, use Bash and run

```bash
set -o pipefail
JOBS=2 OMP_NUM_THREADS=2 bash verify.sh 2>&1 | tee verification.log
```

### Run individual groups

    python3 audit_identities.py
    bash verify_initial.sh
    bash verify_aux.sh
    bash verify_splits.sh

The exact audit expands the rational identities, checks the conversion error of the stored polynomial coefficients, and tests continuity through the second derivative at all knots of all 42 tables. The initial group checks the low and intermediate ranges, the cubic correction and the profile estimates. The auxiliary group checks the local OR estimates, the eight-bit boundary enumeration, the positive-noise induction and the layer comparisons. The split group converts all splines and runs the shape, profile, base-case and split checks.

The scripts use temporary directories. JOBS controls the number of simultaneous split jobs, and OMP_NUM_THREADS controls the OpenMP programs. Both default to 4. OPENMP=0 is available for a serial build of the initial comparisons. For a diagnostic that stops before the universal split comparisons, run

    BASE_ONLY=1 bash verify_splits.sh

The checksums and the coverage script test integrity and task coverage. Verifying the inequalities on the boxes requires the compiled programs.

## Index of computational comparisons

Numbers follow Appendix B. The split programs use the headers in [split/](split/).

| Check | Comparison | Files |
| --- | --- | --- |
| 01 | Taylor coefficients near a dictator | [`certlow.py`](certlow.py) |
| 02 | Polynomial majorants and margins | [`certlow.py`](certlow.py) |
| 03 | Intermediate profiles, five-bit cases and splits | [`middle.cpp`](middle.cpp), [`upper.cpp`](upper.cpp) |
| 04 | Small complements at intermediate correlations | [`cert16.py`](cert16.py) |
| 05 | Polynomial comparison for the cubic increment | [`kernel.py`](kernel.py) |
| 06 | Cubic base cases and split tests | [`cubic.cpp`](cubic.cpp) |
| 07 | Removal profiles and the dictator neighborhood | [`cert16.py`](cert16.py), [`certA.py`](certA.py) |
| 08 | Boundary profile | [`bcert.cpp`](bcert.cpp) |
| 09 | Eight-bit boundary base | [`uplenum.cpp`](uplenum.cpp), [`bcert.cpp`](bcert.cpp) |
| 10 | Shifted two-point inequalities | [`pair_cert.py`](pair_cert.py), [`verifysh.py`](verifysh.py) |
| 11 | Local two-bit OR comparison | [`certann.py`](certann.py) |
| 12 | Strengthened OR comparison | [`certplus.py`](certplus.py) |
| 13 | Local OR bound for $s\le 0.005$ | [`certhighor.py`](certhighor.py) |
| 14 | Positive-noise profiles and splits | [`pos.cpp`](pos.cpp) |
| 15 | Small cubes and shadows | [`radial_small.cpp`](radial_small.cpp), [`radial_tail.cpp`](radial_tail.cpp) |
| 16 | Hamming layer estimates | [`radial_check.py`](radial_check.py), [`radial_tail.py`](radial_tail.py) |
| 17 | Spline conversion and identities | [`split/table.py`](split/table.py), [`audit_identities.py`](audit_identities.py) |
| 18 | Endpoint structure and curvature | [`split/shape.py`](split/shape.py) |
| 19 | Six-bit base | [`split/base.cpp`](split/base.cpp), [`split/lowbase.cpp`](split/lowbase.cpp) |
| 20 | Profile comparisons for exceptional sections | [`split/guard.py`](split/guard.py), [`radial_tail.py`](radial_tail.py) |
| 21 | Universal split comparison | [`split/main.cpp`](split/main.cpp), [`split/kmix.cpp`](split/kmix.cpp), [`split/mix.cpp`](split/mix.cpp), [`split/fast.cpp`](split/fast.cpp), [`split/slope.cpp`](split/slope.cpp), [`split/eff.cpp`](split/eff.cpp), [`split/lift.cpp`](split/lift.cpp) |
| 22 | Task partition and reference counts | [`coverage.py`](coverage.py), [`counts.tsv`](counts.tsv), [`check_logs.py`](check_logs.py) |

## Split comparison

The 56 rows of counts.tsv specify runs covering 1,120 pairs of parameter intervals and original mean knot spans. The k-family suffix is 1,000 times s and the g-family suffix is 100,000 times s. The first g-family pair is used only on a subinterval that starts below 1/400. The two families meet at s = 0.070. Their control values may differ there.

Each row calls the indicated executable with two table suffixes, the first mean-span index, and the exclusive last index. The 28 spans are indexed from 0 to 27. The first and last are restricted to the central range [.0025,.9975]. On the remaining tails the proof uses concavity and linearity.

| Files in split/ | Purpose |
| --- | --- |
| k*.txt and g*.txt | Integer spline controls for B, A1, A2 in units of 10^(-11) |
| table.py | Rational conversion of spline controls to local cubics by de Boor recursion |
| shape.py and guard.py | Curvature, endpoint identities and profile comparisons |
| base.cpp and lowbase.cpp | Six-bit up-set enumeration and integer enclosures |
| main.cpp and kmix.cpp | First family with different grids for proposing weights |
| mix.cpp, fast.cpp, slope.cpp, eff.cpp and lift.cpp | Second family with different proposals, caching and subdivisions |
| Headers | Affine arithmetic, divided differences, posterior coefficients and proposal solver |

The last large-mean comparison also uses radial_tail.py in the root directory. Some split programs prove the inequality without the extra restriction. The linear program only proposes weights. The routines two and quad prove sufficient inequalities on whole boxes of posterior pairs. Appendix A specifies the error budgets and the checks close to a zero split.

## Reproducibility and scope

The split verifier assumes IEEE 754 binary64 with round-to-nearest, correctly rounded square root and gradual underflow. Use the flags in verify_splits.sh, in particular -ffp-contract=off and -fno-fast-math. The remaining programs use rational or integer enclosures.

The reference output in results/split_ranges.log records the original ranges in table order. The manuscript preparation run is summarized in results/full_splits.log in completion order. The logs for the initial, auxiliary, base, identity and coverage checks are in the same directory. Run `python3 check_logs.py` to compare the two recorded runs with counts.tsv. The reference totals are 1,705,959 accepted outer boxes and 2,055,734,916 inner evaluations. The inner counter includes attempts that triggered additional outer subdivisions. Repeating the proof on another system can change these counts through the proposal solver. A new calculation should be judged by successful verification of all parameter ranges.
