# Noise Stability on the Hypercube: Order 1/2

The file NoiseStability_Half.tex is a self-contained LaTeX article. It includes its bibliography. The PDF is supplied for reference. To reproduce the PDF, use pdfLaTeX with the standard AMS packages, Latin Modern or New TX, microtype, booktabs, longtable, enumitem, hyperref and cleveref.

    pdflatex -halt-on-error NoiseStability_Half.tex
    pdflatex -halt-on-error NoiseStability_Half.tex
    pdflatex -halt-on-error NoiseStability_Half.tex

## Reading guide

Theorem 1 concerns the square root of a single posterior probability. Theorem 2 treats the entire interval of orders from 1/2 to 2 and the Shannon limit. Table 1 gives the five overlapping parameter ranges for the proof of Theorem 1.

* Section 2 proves the reduction to increasing and shifted indicators and explains how to recover the equality cases.
* Sections 3–5 prove Theorems 3–5 for s at least 129/400. The upper tail of the intermediate-correlation argument uses the first profile lemma of Section 6. Its proof is independent of Section 4.
* Sections 6–9 prove the estimate at 0 < s ≤ 1/400. These sections include local bounds around dictators and two-bit OR functions and the boundary induction.
* Section 10 bounds the least influence and the cost through the same Hamming layer densities.
* Section 11 treats 1/400 ≤ s ≤ 13/40. Equation (69) compares the parent with section costs that depend on their means. Equation (70) removes factors that vanish when the split tends to zero. Appendix A verifies the choice of weights for every admissible split in Lemma 11.
* Section 12 proves sharpness by odd majorities, derives the exponent transfer including its strictness, and proves a quantitative boundary corollary.
* Appendix B identifies the programs for the 22 numbered green marks.

## Verification

Use a Linux x86-64 host with Python 3.10 or newer, NumPy, SymPy, Bash, GNU coreutils, GNU xargs, and GNU C++17 with libstdc++, 128-bit integers and OpenMP. The reference environment is recorded in results/environment.txt. Run the following commands inside the extracted source directory.

    sha256sum -c SHA256SUMS
    python3 coverage.py counts.tsv
    bash verify.sh

All computations run locally. Keep assertions enabled in both Python and C++. The full script stops on a failed check and its last line on success is “All checks passed.” The following commands run the same groups separately.

    python3 audit_identities.py
    bash verify_initial.sh
    bash verify_aux.sh
    bash verify_splits.sh

The exact audit expands the rational identities, checks the conversion error of the stored polynomial coefficients, and tests continuity through the second derivative at all knots of all 42 tables. The initial group checks the low and intermediate ranges, the cubic correction and the profile estimates. The auxiliary group checks the local OR estimates, the eight-bit boundary enumeration, the positive-noise induction and the layer comparisons. The split group converts all splines and runs the shape, profile, base-case and split checks.

The scripts use temporary directories. JOBS controls the number of simultaneous split jobs, and OMP_NUM_THREADS controls the OpenMP programs. Both default to 4. OPENMP=0 is available for a serial build of the initial comparisons. For a short diagnostic that stops before the universal split comparisons, run

    BASE_ONLY=1 bash verify_splits.sh

The checksums and the coverage script test integrity and task coverage. Verifying the inequalities on the boxes requires the compiled programs.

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

The split verifier assumes IEEE 754 binary64 with round-to-nearest, correctly rounded square root and gradual underflow. Use the flags in verify_splits.sh, in particular -ffp-contract=off and -fno-fast-math. The remaining programs use rational or integer enclosures. This is a computer-assisted proof. It has not been formalized in a proof assistant.

The reference output in results/split_ranges.log records the original ranges in table order. The manuscript preparation run is summarized in results/full_splits.log in completion order. The logs for the initial, auxiliary, base, identity and coverage checks are in the same directory. Run python3 check_logs.py to compare the two recorded runs with counts.tsv. The reference totals are 1,705,959 accepted outer boxes and 2,055,734,916 inner evaluations. The inner counter includes attempts that triggered additional outer subdivisions. Repeating the proof on another system can change these counts through the proposal solver. A new calculation should be judged by successful verification of all parameter ranges.
