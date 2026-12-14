import NoiseStability.Second

/-!
# Tensorization of reverse hypercontractivity for the square-root output

The input is the scalar two-point inequality.  For each of the two output
sections the weighted Euclidean triangle inequality permits replacing
square roots of noisy child values by their averages.  This step does not
require a bound on the dimension or on the input values.
-/

noncomputable section
namespace NoiseStability.Reverse

open Second

/-- Scalar assumption in the normalization of Section 3. -/
def TwoPoint (ρ : ℝ) : Prop :=
  ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
    ((a ^ (1-ρ^2/2 : ℝ) + b ^ (1-ρ^2/2 : ℝ))/2) ^ (1/(2*(1-ρ^2/2)) : ℝ) ≤
      (Real.sqrt (((1+ρ)/2)*a + ((1-ρ)/2)*b) +
        Real.sqrt (((1-ρ)/2)*a + ((1+ρ)/2)*b))/2

variable {n : ℕ}

theorem noise_first (ρ : ℝ) (f : Cube (n+1) → ℝ) (b : Bool) (x : Cube n) :
    noise ρ f (prepend b x) =
      bitWeight ρ b false * noise ρ (fun y => f (prepend false y)) x +
      bitWeight ρ b true * noise ρ (fun y => f (prepend true y)) x := by
  unfold noise
  rw [sum_split]
  simp only [weight_prepend, Finset.mul_sum, mul_assoc]

private lemma avg_nn (f : Cube n → ℝ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg fun x _ => hf x) (card_pos n).le

private theorem weighted_cauchy {u v a b p q : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p*a*Real.sqrt u + q*b*Real.sqrt v ≤
      Real.sqrt (p*a^2 + q*b^2) * Real.sqrt (p*u + q*v) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (p*a^2 + q*b^2) * (p*(Real.sqrt u)^2 + q*(Real.sqrt v)^2) := by
      linarith only [mul_nonneg (mul_nonneg hp hq)
        (sq_nonneg (a * Real.sqrt v - b * Real.sqrt u))]
    _ = _ := by rw [Real.sq_sqrt hu, Real.sq_sqrt hv]

/-- Weighted two-dimensional triangle inequality, written in squared coordinates. -/
theorem sqrt_average {X Y : Cube n → ℝ} {p q : ℝ}
    (hX : ∀ x, 0 ≤ X x) (hY : ∀ x, 0 ≤ Y x) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Real.sqrt (p*(avg fun x => Real.sqrt (X x))^2 + q*(avg fun x => Real.sqrt (Y x))^2)
      ≤ avg (fun x => Real.sqrt (p*X x + q*Y x)) := by
  let a := avg (fun x => Real.sqrt (X x))
  let b := avg (fun x => Real.sqrt (Y x))
  let r := Real.sqrt (p*a^2 + q*b^2)
  let Z := fun x => Real.sqrt (p*X x + q*Y x)
  have h (x : Cube n) : p*a*Real.sqrt (X x) + q*b*Real.sqrt (Y x) ≤ r*Z x :=
    weighted_cauchy (hX x) (hY x) hp hq
  have hs := avg_mono h
  rw [avg_add, avg_mul, avg_mul, avg_mul] at hs
  change p*a*a + q*b*b ≤ r * avg Z at hs
  change r ≤ avg Z
  rcases (Real.sqrt_nonneg (p*a^2 + q*b^2)).eq_or_lt with hr|hr
  · exact hr.symm.trans_le (avg_nn Z (fun x => Real.sqrt_nonneg _))
  · apply le_of_mul_le_mul_left _ hr
    have hsq : r^2 = p*a^2 + q*b^2 := Real.sq_sqrt (by positivity)
    change r*r ≤ r*avg Z
    linarith only [hs, hsq]

private theorem mix_lower {X Y : Cube n → ℝ} {a b p q : ℝ}
    (hX : ∀ x, 0 ≤ X x) (hY : ∀ x, 0 ≤ Y x)
    (hu : Real.sqrt a ≤ avg (fun x => Real.sqrt (X x)))
    (hv : Real.sqrt b ≤ avg (fun x => Real.sqrt (Y x)))
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Real.sqrt (p*a + q*b) ≤ avg (fun x => Real.sqrt (p*X x + q*Y x)) := by
  apply le_trans _ (sqrt_average hX hY hp hq)
  apply Real.sqrt_le_sqrt
  exact add_le_add (mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff.mp hu).2) hp)
    (mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff.mp hv).2) hq)

private theorem regroup {a β : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (a ^ (1/β : ℝ)) = a ^ (1/(2*β) : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha, div_mul_div_comm]
  ring_nf

private theorem tensor_general {ρ β : ℝ}
    (hρ : -1 ≤ ρ) (hr : ρ ≤ 1) (hβ : 0 < β)
    (h2 : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      ((a ^ β + b ^ β)/2) ^ (1/(2*β) : ℝ) ≤
        (Real.sqrt (((1+ρ)/2)*a + ((1-ρ)/2)*b) +
          Real.sqrt (((1-ρ)/2)*a + ((1+ρ)/2)*b))/2)
    {f : Cube n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (avg (fun x => f x ^ β)) ^ (1/(2*β) : ℝ) ≤ half ρ f := by
  induction n with
  | zero =>
    let a := f (fun _ => false)
    have ha : 0 ≤ a := hf _
    have he : ∀ x, f x = a := fun x => congrArg f (Subsingleton.elim _ _)
    have hne (x : Cube 0) : noise ρ f x = a := by
      unfold noise
      simp only [he, ← Finset.sum_mul, weight_sum, one_mul]
    unfold half score
    simp only [hne, he, avg_const, ← Real.rpow_mul ha]
    rw [show β * (1 / (2*β)) = 1/2 by field_simp; ring, Real.sqrt_eq_rpow]
  | succ k ih =>
    let F := fun x => f (prepend false x)
    let G := fun x => f (prepend true x)
    let A := avg (fun x => F x ^ β)
    let B := avg (fun x => G x ^ β)
    have hp : 0 ≤ (1-ρ)/2 := by linarith
    have hq : 0 ≤ (1+ρ)/2 := by linarith
    have hA : 0 ≤ A := avg_nn _ (fun x => Real.rpow_nonneg (hf _) _)
    have hB : 0 ≤ B := avg_nn _ (fun x => Real.rpow_nonneg (hf _) _)
    have hF : ∀ x, 0 ≤ noise ρ F x :=
      fun x => Finset.sum_nonneg fun y _ => mul_nonneg (weight_nonneg hρ hr x y) (hf _)
    have hG : ∀ x, 0 ≤ noise ρ G x :=
      fun x => Finset.sum_nonneg fun y _ => mul_nonneg (weight_nonneg hρ hr x y) (hf _)
    have hu : Real.sqrt (A^(1/β : ℝ)) ≤ avg (fun x => Real.sqrt (noise ρ F x)) := by
      rw [regroup hA]
      exact ih (f := F) (fun x => hf _)
    have hv : Real.sqrt (B^(1/β : ℝ)) ≤ avg (fun x => Real.sqrt (noise ρ G x)) := by
      rw [regroup hB]
      exact ih (f := G) (fun x => hf _)
    have ha := Real.rpow_nonneg hA (1/β)
    have hb := Real.rpow_nonneg hB (1/β)
    have hc := h2 ha hb
    rw [← Real.rpow_mul hA, ← Real.rpow_mul hB, show (1/β)*β = 1 by field_simp,
      Real.rpow_one, Real.rpow_one] at hc
    unfold half score
    rw [avg_split, avg_split (fun x => Real.sqrt (noise ρ f x))]
    apply le_trans hc
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simp only [noise_first]
    exact add_le_add (mix_lower hF hG hu hv hq hp) (mix_lower hF hG hu hv hp hq)

/-- Reverse hypercontractivity in the parameter range of the low-correlation theorem. -/
theorem tensor {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1/2) (h2 : TwoPoint ρ)
    {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (avg (fun x => f x ^ (1-ρ^2/2 : ℝ))) ^ (1/(2*(1-ρ^2/2)) : ℝ) ≤ half ρ f :=
  tensor_general (ρ := ρ) (β := 1 - ρ^2/2) (by linarith) (by linarith)
    (by nlinarith) h2 hf

end NoiseStability.Reverse
