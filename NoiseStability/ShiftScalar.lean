import NoiseStability.Boundary

/-!
# The shifted boundary comparison for j = 1

The substitution t = x + z makes all coefficients nonnegative apart from
one quadratic term. Completing a square proves the claim on the larger
cone 0 ≤ x ≤ t. The proof includes the case x = 0.
-/
noncomputable section
namespace NoiseStability.ShiftScalar
open Boundary

def remPoly (x z : ℝ) :=
  (490*x^2-5)^2 + 521*x^2 + 32340*x^3 + 330*x +
  2941225*z^6 + z^5*(17647350*x + 2521050) +
  z^4*(38235925*x^2 + 12605250*x + 932127) +
  z^3*(35294700*x^3 + 21849100*x^2 + 3449796*x + 148820) +
  z^2*(11764900*x^4 + 15126300*x^3 + 4004574*x^2 + 327012*x + 9951) +
  z*(3361400*x^4 + 1666980*x^3 + 170716*x^2 + 8022*x + 402)

set_option maxHeartbeats 4000000 in
lemma square (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    (2*D (x+z)-D (x+z+x)+2*x)^2 ≤ (D z+2*x)^2+4*x^2 := by
  let M := (1+7*z)^2 * (1+7*(x+z))^2 * (1+7*(x+z+x))^2
  have hM : 0 < M := by unfold M; positivity
  apply sub_nonneg.mp
  apply le_of_mul_le_mul_left _ (show 0 < 25*M by positivity)
  rw [mul_zero]
  calc
    0 ≤ 4*x^2*remPoly x z := by unfold remPoly; positivity
    _ = _ := by
      unfold remPoly D M
      field_simp
      ring

theorem scalar (t x : ℝ) (hx : 0 ≤ x) (h : x ≤ t) (_ : t+x ≤ 1) :
    2*D t ≤ D (t+x) + Real.sqrt ((D (t-x)+2*x)^2+4*x^2) - 2*x := by
  have hh := square x (t-x) hx (sub_nonneg.mpr h)
  rw [show x+(t-x) = t by ring] at hh
  have hle : 2*D t-D (t+x)+2*x ≤ Real.sqrt ((D (t-x)+2*x)^2+4*x^2) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    exact hh
  linarith only [hle]

end NoiseStability.ShiftScalar
