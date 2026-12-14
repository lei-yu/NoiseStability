# Noise Stability on the Hypercube: Order 1/2

This Lean formalization accompanies the paper of the same title. It uses Lean 4.19.0 and Mathlib v4.19.0. Section numbers and numbered computational checks refer to the paper. The mathematical comments in the source files are in English.

**Scope of the formalization.** The half-order lower bound in arbitrary dimension in Theorem 1 and the full range of orders in Theorem 2 remain conditional on `NoiseStability.Remaining`. The project does not yet prove this proposition. Lean proofs of the sharpness of the lower endpoint in Theorem 1, the equivalence of the two main inequalities including their equality cases, and several special cases are independent of this assumption.

**Verification results.** All 44 modules compiled in a clean output directory with no warnings. The 12,328-line single-file edition also compiled independently. Of the 71 public declarations audited, 4 depend on no axioms and 67 depend only on `propext`, `Classical.choice`, and `Quot.sound`. The Lean proofs use no `sorry`, `admit`, `native_decide`, or user-defined axioms. A separate check of the spline grid passed all 3,720,000 integer comparisons.

## Getting started and reproducing the checks

The single-file edition, `NoiseStability_Half.lean`, imports only Std and Mathlib. Place it in an existing Mathlib v4.19.0 project and run `lake env lean NoiseStability_Half.lean`. Use one edition at a time because the single-file and modular editions declare the same names.

For the modular edition, start with the three propositions in `NoiseStability/Statements.lean`, then inspect `Remaining` in `NoiseStability/Main.lean`. You can check each module individually once its imports have been built. With elan, Git, and Python 3.9 or later installed, run the following commands from the root of the extracted project.

```bash
lake update
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run scripts/check_spline_grid.lean
```

The initial setup requires internet access to download Lean, Mathlib, and their dependencies. For a clean rebuild and audit, run

```bash
lake env python3 scripts/verify.py
```

The script compiles all modules in dependency order in a fresh temporary directory, checks theorem signatures and axiom dependencies, and runs the separate spline-grid check. Set `JOBS=1` to run one compilation at a time. The accompanying `verification.log` records the results and the SHA-256 digest of each module's source file. The recorded run invoked the Lean compiler directly with locally installed, pinned Mathlib dependencies. The Lake commands above reproduce the checks on a machine with internet access.

**How to read the audit.** `#print axioms` lists only axiom dependencies. An unproved hypothesis can also appear as an argument in a theorem's type. Inspect `#check theorem1`, `#print Remaining`, and the fields of the corresponding structures. Even when the audit lists only Lean's standard foundational axioms, a proof of `Remaining → OneSidedHalf` still requires a proof of `Remaining` to establish `OneSidedHalf`.

## Notation

The definition `Cube n := Fin n → Bool` encodes −1 as `false` and +1 as `true`. Functions are real-valued, with `Boolean f` restricting their values to 0 and 1. The operator `avg` takes the uniform average over the finite cube, and `noise ρ f` applies the product transition kernel. The one-sided quantity `half ρ f` is the average of the square root of the noisy posterior. The benchmark `benchmark ρ` is the average of the square roots of the two probabilities $(1-ρ)/2$ and $(1+ρ)/2$.

The predicate `Dictator f` allows either sign of a coordinate. For `boundary α f`, each vertex where $f=0$ contributes the number of its neighbors in the support of $f$, raised to the power $α$. All other vertices contribute zero. The average is over the entire cube.

## Results independent of `Remaining`

The table omits the outer namespace `NoiseStability.` from declaration names. Throughout, $s=\sqrt{1-\rho^2}$.

| Paper section | Lean declarations | Result or hypotheses |
|---|---|---|
| §§1–2 | `score_dictator`, `score_neg`, `score_zero`, `score_one` | The dictator value, invariance under a change in the sign of the correlation, and the endpoint values |
| §2 | `compress` | Monotone compression and transfer of the equality case back to the original function |
| §3 | `reverse_half`, `lowL_bound`, `lowL_strict` | Reverse hypercontractivity at low correlation and an estimate for nested sections that reduces strictness near dictators to the endpoint δ = 9/40 |
| §3 | `psi_lower`, `lowBound_strict` | Two scalar inequalities in the low-correlation argument |
| §4 | `MidQuartic.exists_mid_quartic` | A quartic lower bound on the gain at intermediate correlations |
| §5 | `CubicCheck.mark05`, `CubicCheck.increment` | The polynomial certificate for check 05 and a lower bound on the increment derived from the scalar equation |
| §6 | `Pair.pair`, `Removal.refined` | The two-point comparison and the induction for a given admissible profile |
| §6 | `UpperTail.half_ge_rho` | An explicit upper-tail lower bound for functions of mean at least 0.998 when s ≤ 0.54 and 0 ≤ ρ < 1 |
| §6 | `FullRadius.near_dictator_full` | Strictness at high correlation when the distance to a signed dictator is positive and at most 1/25 |
| §§7, 12 | `shifted_boundary`, `small_boundary`, `quantitative_near` | The shifted boundary estimate, the small-set bound, and the quantitative conclusion within distance 1/100 of a signed dictator |
| §9 | `SmallChecks.layer37` | Integer checks for the 37-bit layer bound and extension to each linear segment |
| §11 | `Spline.select_any`, `Spline.Selection.strictConcave` | Selection of a profile from two families of control points and strict concavity of the corrected cost |
| §11 and appendices | `Certificates.k_coefficients`, `Certificates.g_coefficients`, `Coverage.partition` | Integer certificates for the spline control points and coverage of the listed tasks |
| §12 | `second_moment_strict`, `two_contact`, `transfer_gap` | Strictness of the second-moment inequality, two-point contact, and a bound on the Tsallis deficit |
| §12 | `half_iff_tsallis` | Equivalence of the half-order and full-range Tsallis inequalities, including the equality cases |
| §12 | `first_variation`, `boundary_majority`, `sharpness_rho` | The boundary expansion and majority-function counterexamples for every 0 < α < 1/2 |
| Example in §1 | `SmallChecks.four_asymmetry` | The difference between the leading terms for a set and its complement in dimension four |
| Additional results | `sharp_of_band`, `tsallis_small` | A sufficient condition when all posterior values lie between the two dictator posteriors, and the full result in dimensions at most two |

## Remaining proof obligations

| Range | Structure or proposition | What remains to be proved |
|---|---|---|
| 0 < ρ ≤ 1/2 | `LowChecks` | The strict scalar inequality at δ = 9/40 and the spectral and even-part estimates for functions far from dictators |
| 1/2 ≤ ρ ≤ 183/200 | `Profiles.Middle` | Construction of the profile, the low-dimensional base cases, the estimates at both ends of the mean interval, and strict gain in the splitting step |
| 183/200 ≤ ρ ≤ √143359 / 400 | `Profiles.Cubic` | The crossover inequalities for the two profiles, the small-mean estimate, the low-dimensional base cases, and both split comparisons for the cubic correction |
| 1/400 ≤ s ≤ 13/40 | `Spline.Numerics` | The six-dimensional base case for the selected spline, the radial and annular estimates, the remaining profile comparisons, and feasibility of the split comparison on the entire square |
| 0 < s ≤ 1/400 | `HighInputs` | The quantitative estimate for increasing balanced functions at distance at least 1/125 from every positive dictator |

The theorem `interior` proves that the five ranges cover all interior correlations and transfers the equality cases. The outstanding hypotheses include analytic inequalities and combinatorial induction arguments. Successful execution of the paper's original programs alone cannot discharge them in Lean.

### Corollary 3

The theorem `corollary3` requires only `Boundary.FarEstimate`, the estimate in the last row of the table. To retain the constants in the paper, `TinyProfile.lean` uses

$$
 B(t)=t(1-t)\left(1.61-0.75t(1-t)+\frac{1}{1+30t}\right).
$$

For $0\le t\le 0.01$, the proof establishes `B(t) ≥ 2t + 2 min(0.28t, 0.00012)`. Passing to the limit in `Removal.boundary_refined` gives the required small-set bound. The theorems `ShiftScalar.scalar` and `Shifted.shifted` give the shifted estimate for the other section.

The theorem `Boundary.sorting` tracks the distances before and after sorting each coordinate. The proposition `Boundary.Quantitative` asserts that the lower bound holds for some signed dictator. This is equivalent to stating it in terms of the nearest dictator because the lower bound is nondecreasing in the distance and the set of signed dictators is finite.

## Reference materials and computational certificates

The `reference/` directory contains the paper, its LaTeX source, the Python and C++ programs, the spline control tables, and the original run logs. These files supply the mathematical statements and data. Compiling the Lean proofs does not require running the original programs. The appendix to the paper indexes 22 computational checks.

- **Check 05.** The script `scripts/cubic_coeffs.py` uses SymPy to generate the coefficients. Lean verifies the polynomial identities and sign conditions on the closed intervals, including the endpoints.
- **Check 18.** The command `scripts/extract_splines.py reference/split` reads the 42 tables row by row as integers. The files `Certificates.lean` and `Curvature.lean` provide the control-point certificates and their analytic consequences. The executable grid check is a separate diagnostic.
- **Check 22.** The script `scripts/job_data.py` generates `Jobs.lean` from the original task list. The coverage theorem verifies the order, ranges, and multiplicities of all 1,120 tasks. The counting theorem checks the aggregate totals. Check 21 still requires a proof of the comparison on each parameter box.

The script `scripts/single_file.py` assembles the single-file edition in dependency order and preserves the proofs in each module. The project includes all generated Lean files, so Lean verification requires neither SymPy nor data regeneration.
