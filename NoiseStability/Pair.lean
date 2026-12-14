import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two-point estimate for removals (Section 6.1)

The proof normalizes the square roots by their maximum.  With the notation of
the paper, set `t = U * V`.  The identities
`t² - r² = σ² (1-r²)²` and `d (2 + 2r + d) = 2 (t-r)` suffice at both
endpoints of the concave quadratic.  In particular the elementary bound
`t - r ≤ σ (1-r²)` replaces a convexity argument for the function of `r`.
The proof never divides by `d`, so it includes zero gain.
-/

noncomputable section

namespace NoiseStability.Pair

def H (u : ℝ) : ℝ := 2 * (Real.sqrt (1 - u) - (1 - u))

def W (u : ℝ) : ℝ := (1 - Real.sqrt (1 - u)) ^ 2

def S (u v : ℝ) : ℝ := (H u + H v) / 2

def D (p u v : ℝ) : ℝ :=
  (H ((1 - p) * u + p * v) + H (p * u + (1 - p) * v)) / 2 - S u v

def sigma (p : ℝ) : ℝ := Real.sqrt (p * (1 - p))

theorem W_eq {u : ℝ} (hu : u ≤ 1) : W u = u - H u := by
  unfold W H
  linarith only [Real.sq_sqrt (sub_nonneg.mpr hu)]

theorem S_comm (u v : ℝ) : S u v = S v u := by
  unfold S
  rw [add_comm (H u)]

theorem D_comm (p u v : ℝ) : D p u v = D p v u := by
  unfold D
  rw [S_comm u v, add_comm ((1 - p) * u), add_comm (p * u)]
  ring

private lemma sq_order {x y : ℝ} (hy : 0 ≤ y) (hs : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra h
  have hlt : y < x := lt_of_not_ge h
  have hp : 0 < x + y := by linarith only [hy, hlt]
  linarith only [hs, mul_pos (sub_pos.mpr hlt) hp]

/-- Difference between the two sides after scaling out the larger root. -/
def residual (r σ d a : ℝ) : ℝ :=
  d * (2 * (1 + r) - 2 * a * (1 + r ^ 2) + (1 + σ) * d) -
    σ ^ 2 * (1 - r) ^ 2 * (2 - a * (1 + r)) ^ 2

private lemma at_zero {r σ t d : ℝ} (hr : 0 ≤ r) (hσ : 0 ≤ σ)
    (hlt : r ≤ t) (hut : 2 * t ≤ 1 + r ^ 2)
    (ht : t ^ 2 - r ^ 2 = σ ^ 2 * (1 - r ^ 2) ^ 2)
    (hd : d * (2 + 2 * r + d) = 2 * (t - r)) :
    0 ≤ residual r σ d 0 := by
  have h : 4 * σ ^ 2 * (1 - r) ^ 2 ≤ 2 * (t - r) := by
    apply le_of_mul_le_mul_left _ (show 0 < (1 + r) ^ 2 by positivity)
    calc
      (1 + r) ^ 2 * (4 * σ ^ 2 * (1 - r) ^ 2)
          = 4 * (σ ^ 2 * (1 - r ^ 2) ^ 2) := by ring
      _ = 4 * (t ^ 2 - r ^ 2) := by rw [ht]
      _ = (2 * (t - r)) * (2 * (t + r)) := by ring
      _ ≤ (2 * (t - r)) * (1 + r) ^ 2 :=
        mul_le_mul_of_nonneg_left (by linarith only [hut])
          (mul_nonneg (by norm_num) (sub_nonneg.mpr hlt))
      _ = (1 + r) ^ 2 * (2 * (t - r)) := mul_comm _ _
  unfold residual
  linarith only [hd, h, mul_nonneg hσ (sq_nonneg d)]

private lemma upper_d {r σ t d : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hσ : 0 ≤ σ) (hlt : r ≤ t)
    (ht : t ^ 2 - r ^ 2 = σ ^ 2 * (1 - r ^ 2) ^ 2)
    (hd : d * (2 + 2 * r + d) = 2 * (t - r)) :
    (1 - r) ^ 2 * ((2 + 2 * r) * d + d ^ 2 / 2) ≤ 2 * σ * (1 + r) ^ 2 := by
  have hr2 : 0 ≤ 1 - r ^ 2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ 1 + r by positivity)]
  have hdiff : t - r ≤ σ * (1 - r ^ 2) := by
    apply sq_order (mul_nonneg hσ hr2)
    rw [mul_pow, ← ht]
    linarith only [mul_nonneg hr (sub_nonneg.mpr hlt)]
  have htσ : t - r ≤ σ := by
    linarith only [hdiff, mul_nonneg hσ (sq_nonneg r)]
  have hb : (2 + 2 * r) * d + d ^ 2 / 2 ≤ 2 * σ := by
    linarith only [hd, htσ, sq_nonneg d]
  calc
    _ ≤ (1 - r) ^ 2 * (2 * σ) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = 2 * σ * (1 - r) ^ 2 := mul_comm _ _
    _ ≤ 2 * σ * (1 + r) ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [hr]) (by positivity)

set_option maxHeartbeats 600000 in
private lemma at_one {r σ t d : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hσ : 0 ≤ σ) (hlt : r ≤ t) (hd0 : 0 ≤ d)
    (ht : t ^ 2 - r ^ 2 = σ ^ 2 * (1 - r ^ 2) ^ 2)
    (hd : d * (2 + 2 * r + d) = 2 * (t - r)) :
    0 ≤ residual r σ d 1 := by
  have h1 : 0 ≤ 1 - r ^ 2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ 1 + r by positivity)]
  have h2 : 0 ≤ 1 + 5 * r - r ^ 2 - r ^ 3 := by
    linarith only [h1, mul_nonneg hr h1, hr]
  have h3 := sub_nonneg.mpr (upper_d hr hr' hσ hlt ht hd)
  have he : t + r = 2 * r + (1 + r) * d + d ^ 2 / 2 := by
    linarith only [hd]
  have hmid : (1 - r) ^ 2 * (2 + 2 * r + d) * (t + r) ≤
      2 * (1 + r) ^ 2 * (2 * r * (1 - r) + (1 + σ) * d) := by
    apply sub_nonneg.mp
    rw [he]
    calc
      0 ≤ 8 * r ^ 2 * (1 - r ^ 2) + 2 * r * d * (1 + 5 * r - r ^ 2 - r ^ 3)
          + d * (2 * σ * (1 + r) ^ 2 - (1 - r) ^ 2 * ((2 + 2 * r) * d + d ^ 2 / 2)) :=
        add_nonneg
          (add_nonneg (mul_nonneg (by positivity) h1) (mul_nonneg (by positivity) h2))
          (mul_nonneg hd0 h3)
      _ = _ := by ring
  unfold residual
  apply sub_nonneg.mpr
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (1 + r) ^ 2 by positivity)
  calc
    _ = 2 * (σ ^ 2 * (1 - r ^ 2) ^ 2) * (1 - r) ^ 2 := by ring
    _ = 2 * (t ^ 2 - r ^ 2) * (1 - r) ^ 2 := by rw [ht]
    _ = 2 * (t - r) * (1 - r) ^ 2 * (t + r) := by ring
    _ = d * ((1 - r) ^ 2 * (2 + 2 * r + d) * (t + r)) := by rw [← hd]; ring
    _ ≤ d * (2 * (1 + r) ^ 2 * (2 * r * (1 - r) + (1 + σ) * d)) :=
      mul_le_mul_of_nonneg_left hmid hd0
    _ = _ := by ring

/-- Both endpoint estimates imply the comparison for every admissible scale. -/
theorem normalized {r σ t d a : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hσ : 0 ≤ σ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (ht0 : 0 ≤ t) (hut : 2 * t ≤ 1 + r ^ 2)
    (ht : t ^ 2 - r ^ 2 = σ ^ 2 * (1 - r ^ 2) ^ 2)
    (hd : d * (2 + 2 * r + d) = 2 * (t - r)) (hd' : 0 < 2 + 2 * r + d) :
    0 ≤ d ∧ 0 ≤ residual r σ d a := by
  have hlt : r ≤ t := by
    apply sq_order ht0
    apply sub_nonneg.mp
    rw [ht]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hd0 : 0 ≤ d := by
    apply le_of_mul_le_mul_right _ hd'
    rw [zero_mul, hd]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hlt)
  have h0 := at_zero hr hσ hlt hut ht hd
  have h1 := at_one hr hr' hσ hlt hd0 ht hd
  refine ⟨hd0, ?_⟩
  have hconc : residual r σ d a =
      (1 - a) * residual r σ d 0 + a * residual r σ d 1 +
      a * (1 - a) * (σ * (1 - r) * (1 + r)) ^ 2 := by
    unfold residual
    ring
  rw [hconc]
  exact add_nonneg
    (add_nonneg (mul_nonneg (sub_nonneg.mpr ha') h0) (mul_nonneg ha h1))
    (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha')) (sq_nonneg _))

/-- The product of the two normalized square roots gives the scalar parameter. -/
private lemma compare_roots {p r a U V : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hu2 : U ^ 2 = 1 - p + p * r ^ 2) (hv2 : V ^ 2 = p + (1 - p) * r ^ 2) :
    0 ≤ U + V - 1 - r ∧ 0 ≤ residual r (sigma p) (U + V - 1 - r) a := by
  have hs : sigma p ^ 2 = p * (1 - p) :=
    Real.sq_sqrt (mul_nonneg hp (sub_nonneg.mpr hp'))
  apply normalized (σ := sigma p) (t := U * V) hr hr' (Real.sqrt_nonneg _) ha ha' (mul_nonneg hu hv)
  · linarith only [hu2, hv2, sq_nonneg (U - V)]
  · rw [mul_pow, hu2, hv2, hs]
    ring
  · linarith only [hu2, hv2]
  · linarith only [hu, hv, hr]

set_option maxHeartbeats 800000 in
/-- The estimate with the larger square root in the first position. -/
private lemma ordered {p u v : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) :
    0 ≤ D p u v ∧
      sigma p ^ 2 * (W v - W u) ^ 2 ≤ D p u v * (2 * S u v + (1 + sigma p) * D p u v) := by
  rcases lt_or_eq_of_le (huv.trans hv) with hu' | hu'
  · let a := Real.sqrt (1 - u)
    let b := Real.sqrt (1 - v)
    let X := Real.sqrt (1 - ((1 - p) * u + p * v))
    let Y := Real.sqrt (1 - (p * u + (1 - p) * v))
    let r := b / a
    let U := X / a
    let V := Y / a
    let d := U + V - 1 - r
    have ha : 0 < a := Real.sqrt_pos.2 (sub_pos.mpr hu')
    have ha2 : a ^ 2 = 1 - u := Real.sq_sqrt (sub_nonneg.mpr hu'.le)
    have hb2 : b ^ 2 = 1 - v := Real.sq_sqrt (sub_nonneg.mpr hv)
    have ha' : a ≤ 1 := sq_order (by norm_num) (by linarith only [ha2, hu])
    have hb : b ≤ a := sq_order ha.le (by linarith only [ha2, hb2, huv])
    have hr : 0 ≤ r := div_nonneg (Real.sqrt_nonneg _) ha.le
    have hr' : r ≤ 1 := (div_le_iff₀ ha).mpr (by simpa only [one_mul] using hb)
    have hU : 0 ≤ U := div_nonneg (Real.sqrt_nonneg _) ha.le
    have hV : 0 ≤ V := div_nonneg (Real.sqrt_nonneg _) ha.le
    have har : a * r = b := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ ha.ne'
    have haU : a * U = X := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ ha.ne'
    have haV : a * V = Y := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ ha.ne'
    have har2 : a ^ 2 * r ^ 2 = 1 - v := by rw [← mul_pow, har, hb2]
    have hx2 : X ^ 2 = 1 - ((1 - p) * u + p * v) := by
      apply Real.sq_sqrt
      linarith only [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hu'.le),
        mul_nonneg hp (sub_nonneg.mpr hv)]
    have hy2 : Y ^ 2 = 1 - (p * u + (1 - p) * v) := by
      apply Real.sq_sqrt
      linarith only [mul_nonneg hp (sub_nonneg.mpr hu'.le),
        mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hv)]
    have hU2 : U ^ 2 = 1 - p + p * r ^ 2 := by
      apply mul_left_cancel₀ (pow_pos ha 2).ne'
      calc
        a ^ 2 * U ^ 2 = 1 - ((1 - p) * u + p * v) := by rw [← mul_pow, haU, hx2]
        _ = (1 - p) * a ^ 2 + p * (a ^ 2 * r ^ 2) := by rw [har2, ha2]; ring
        _ = _ := by ring
    have hV2 : V ^ 2 = p + (1 - p) * r ^ 2 := by
      apply mul_left_cancel₀ (pow_pos ha 2).ne'
      calc
        a ^ 2 * V ^ 2 = 1 - (p * u + (1 - p) * v) := by rw [← mul_pow, haV, hy2]
        _ = p * a ^ 2 + (1 - p) * (a ^ 2 * r ^ 2) := by rw [har2, ha2]; ring
        _ = _ := by ring
    have result : 0 ≤ d ∧ 0 ≤ residual r (sigma p) d a :=
      compare_roots hp hp' hr hr' ha.le ha' hU hV hU2 hV2
    have hs : S u v = a * (1 + r) - a ^ 2 * (1 + r ^ 2) := by
      change (2 * (a - (1 - u)) + 2 * (b - (1 - v))) / 2 = _
      rw [← ha2, ← hb2, ← har]
      ring
    have hD : D p u v = a * d := by
      calc
        D p u v = X + Y - a - b := by
          unfold D S H
          dsimp [X, Y, a, b]
          ring
        _ = a * d := by
          rw [← haU, ← haV, ← har]
          dsimp [d]
          ring
    have hw : W v - W u = a * (1 - r) * (2 - a * (1 + r)) := by
      change (1 - b) ^ 2 - (1 - a) ^ 2 = _
      rw [← har]
      ring
    rw [hD, hs, hw]
    refine ⟨mul_nonneg ha.le result.1, ?_⟩
    apply sub_nonneg.mp
    calc
      0 ≤ a ^ 2 * residual r (sigma p) d a := mul_nonneg (sq_nonneg _) result.2
      _ = _ := by unfold residual; ring
  · have hv' : v = 1 := le_antisymm hv (hu' ▸ huv)
    subst u
    subst v
    have hd : D p 1 1 = 0 := by
      unfold D S
      rw [show (1 - p) * 1 + p * 1 = 1 by ring, show p * 1 + (1 - p) * 1 = 1 by ring]
      ring
    simp [hd]

/-- Section 6, Lemma 2. Symmetry also covers all crossover probabilities up to one. -/
theorem pair {p u v : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    0 ≤ D p u v ∧
      sigma p ^ 2 * (W v - W u) ^ 2 ≤ D p u v * (2 * S u v + (1 + sigma p) * D p u v) := by
  rcases le_total u v with h | h
  · exact ordered hp hp' hu hv' h
  · have hx := ordered hp hp' hv hu' h
    rw [D_comm p v u, S_comm v u, show (W u - W v) ^ 2 = (W v - W u) ^ 2 by ring] at hx
    exact hx

/-- The weaker, simpler version used for the upper-tail profile. -/
theorem pair_basic {p u v : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    sigma p ^ 2 / 2 * (W v - W u) ^ 2 ≤ D p u v * (S u v + D p u v) := by
  have hσ : sigma p ≤ 1 := by
    apply sq_order (by norm_num)
    unfold sigma
    rw [Real.sq_sqrt (mul_nonneg hp (sub_nonneg.mpr hp'))]
    linarith only [sq_nonneg (p - 1 / 2)]
  linarith only [(pair hp hp' hu hu' hv hv').2,
    mul_nonneg (sub_nonneg.mpr hσ) (sq_nonneg (D p u v))]

/-! ## Averaging the pointwise inequality -/

theorem H_nonneg {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : 0 ≤ H u := by
  have h : 1 - u ≤ Real.sqrt (1 - u) := by
    apply sq_order (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (sub_nonneg.mpr hu')]
    linarith only [mul_nonneg hu (sub_nonneg.mpr hu')]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr h)

private theorem sum_bound {ι : Type*} (s : Finset ι) (f g h : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hfg : ∀ i, h i ^ 2 ≤ f i * g i) :
    (∑ i ∈ s, h i) ^ 2 ≤ (∑ i ∈ s, f i) * (∑ i ∈ s, g i) := by
  have ha : |∑ i ∈ s, h i| ≤ ∑ i ∈ s, Real.sqrt (f i) * Real.sqrt (g i) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    apply sq_order (by positivity)
    rw [sq_abs, mul_pow, Real.sq_sqrt (hf i), Real.sq_sqrt (hg i)]
    exact hfg i
  have ha' := mul_self_le_mul_self (abs_nonneg _) ha
  rw [← sq, ← sq, sq_abs] at ha'
  apply ha'.trans
  have hc := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (f i)) (fun i => Real.sqrt (g i))
  simp only [fun i => Real.sq_sqrt (hf i), fun i => Real.sq_sqrt (hg i)] at hc
  exact hc

/-- The counterpart of `pair` under an arbitrary finite nonnegative measure.
Setting each weight equal to the reciprocal of the cardinality gives the
Cauchy–Schwarz step in the removal induction. -/
theorem pair_sum {ι : Type*} (s : Finset ι) (w u v : ι → ℝ) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    0 ≤ (∑ i ∈ s, w i * D p (u i) (v i)) ∧
    sigma p ^ 2 * (∑ i ∈ s, w i * (W (v i) - W (u i))) ^ 2 ≤
      (∑ i ∈ s, w i * D p (u i) (v i)) *
        (2 * (∑ i ∈ s, w i * S (u i) (v i)) +
          (1 + sigma p) * (∑ i ∈ s, w i * D p (u i) (v i))) := by
  have hpairs (i : ι) := pair hp hp' (hu i).1 (hu i).2 (hv i).1 (hv i).2
  have hd (i : ι) := mul_nonneg (hw i) (hpairs i).1
  refine ⟨Finset.sum_nonneg (fun i _ => hd i), ?_⟩
  rw [← mul_pow, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_bound s _ _ _ hd
  · intro i
    have hs : 0 ≤ S (u i) (v i) :=
      div_nonneg (add_nonneg (H_nonneg (hu i).1 (hu i).2) (H_nonneg (hv i).1 (hv i).2))
        (by norm_num)
    have hσ : 0 ≤ sigma p := Real.sqrt_nonneg _
    exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hw i) hs))
      (mul_nonneg (by positivity) (hd i))
  · intro i
    calc
      _ = w i ^ 2 * (sigma p ^ 2 * (W (v i) - W (u i)) ^ 2) := by ring
      _ ≤ w i ^ 2 * (D p (u i) (v i) *
          (2 * S (u i) (v i) + (1 + sigma p) * D p (u i) (v i))) :=
        mul_le_mul_of_nonneg_left (hpairs i).2 (sq_nonneg _)
      _ = _ := by ring

/-- Substitution of the three expectation identities in Section 6.2. -/
theorem removal_normalize {σ x b y z : ℝ} (hσ : 0 < σ)
    (h0 : 0 ≤ 2 * σ * (b - (y + z) / 2))
    (h : σ ^ 2 * (2 * x - 2 * σ * (y - z)) ^ 2 ≤
      (2 * σ * (b - (y + z) / 2)) *
        (2 * (2 * σ * ((y + z) / 2)) + (1 + σ) * (2 * σ * (b - (y + z) / 2)))) :
    (y + z) / 2 ≤ b ∧
      ((y + z) / 2) ^ 2 + (x - σ * (y - z)) ^ 2 ≤
        b ^ 2 + σ * (b - (y + z) / 2) ^ 2 := by
  constructor
  · apply sub_nonneg.mp
    apply le_of_mul_le_mul_left _ (show 0 < 2 * σ by positivity)
    rwa [mul_zero]
  · apply le_of_mul_le_mul_left _ (show 0 < 4 * σ ^ 2 by positivity)
    linarith only [h]

/-! ## Two scalar induction steps

Here `u, v` are the prescribed lower bounds on the normalized child costs
`y, z`. The two lemmas only assume the displayed profile inequalities at the
split under consideration. They do not certify that any numerical profile
satisfies these hypotheses at every split.
-/

set_option maxHeartbeats 800000 in
/-- Lemma 3, after the pointwise comparison and averaging. This proof
compares the quadratic expressions directly and avoids differentiating
the positive root at a possible zero. -/
theorem upper_tail_step {σ x b y z u v B : ℝ}
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 34 / 100)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : u ≤ y) (hz : v ≤ z)
    (hb : (y + z) / 2 ≤ b)
    (hmix : (x - σ * (y - z)) ^ 2 ≤ 2 * b * (b - (y + z) / 2))
    (hprofile : 2 * B * (B - (u + v) / 2) ≤ (x - σ * (u - v)) ^ 2) :
    B ≤ b := by
  let M := (y + z) / 2
  let A := (u + v) / 2
  let t := x - σ * (y - z)
  let e := (y - u) - (z - v)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAM : A ≤ M := by dsimp [A, M]; linarith only [hy, hz]
  have hMb : M ≤ b := hb
  have hb0 := hA.trans (hAM.trans hMb)
  have h8 : 8 * σ ^ 2 ≤ 1 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hσ') (show 0 ≤ 34 / 100 + σ by positivity)]
  have ht : (2 * σ * t) ^ 2 ≤ (b - M / 2) ^ 2 := by
    have ht' : t ^ 2 ≤ 2 * b * (b - M) := hmix
    calc
      (2 * σ * t) ^ 2 = (8 * σ ^ 2) * t ^ 2 / 2 := by ring
      _ ≤ 1 * t ^ 2 / 2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h8 (sq_nonneg _)) (by norm_num)
      _ = t ^ 2 / 2 := by ring
      _ ≤ 2 * b * (b - M) / 2 := div_le_div_of_nonneg_right ht' (by norm_num)
      _ = b * (b - M) := by ring
      _ ≤ _ := by linarith only [sq_nonneg M]
  have hmid : 0 ≤ b - M / 2 := by linarith only [hMb, hb0]
  have hp := sq_order hmid ht
  have hn := sq_order hmid (show (-(2 * σ * t)) ^ 2 ≤ (b - M / 2) ^ 2 by
    rw [neg_sq]; exact ht)
  have hcross : 2 * σ * t * e ≤ (2 * b - M) * (M - A) := by
    dsimp only [e, M, A] at hp hn ⊢
    linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hy),
      mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hz)]
  have he : e ^ 2 ≤ 4 * (M - A) ^ 2 := by
    dsimp [e, M, A]
    linarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz)]
  have hs : σ ^ 2 * e ^ 2 ≤ M * (M - A) := by
    linarith only [mul_le_mul_of_nonneg_right h8 (sq_nonneg e), he,
      mul_nonneg hA (sub_nonneg.mpr hAM), sq_nonneg (M - A)]
  have hbound : (x - σ * (u - v)) ^ 2 ≤ 2 * b * (b - A) := by
    have ht' : t ^ 2 ≤ 2 * b * (b - M) := hmix
    rw [show x - σ * (u - v) = t + σ * e by dsimp [t, e]; ring]
    linarith only [ht', hcross, hs]
  have hf : 2 * B * (B - A) ≤ 2 * b * (b - A) := hprofile.trans hbound
  apply le_of_not_gt
  intro hlt
  have hpos : 0 < B + b - A := by linarith only [hb0, hlt, hAM, hMb]
  linarith only [hf, mul_pos (sub_pos.mpr hlt) hpos]

/-- The lower bound on the section average from `B(t) ≥ t(1-t)`. -/
theorem profile_sum_lower {x m u v : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 4) (hl : x ≤ m) (hr : x ≤ 1 - m)
    (hu : (m + x) * (1 - (m + x)) ≤ u)
    (hv : (m - x) * (1 - (m - x)) ≤ v) :
    x ≤ u + v := by
  linarith only [hu, hv, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr),
    mul_nonneg hx (sub_nonneg.mpr hx')]

set_option maxHeartbeats 800000 in
/-- Lemma 4. The comparison of the two section pairs uses
`(y-z)² + (y+z)² = 2(y²+z²)`, so no derivative argument is required. -/
theorem refined_step {σ x b y z u v B : ℝ}
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 202 / 1000) (hx : 0 ≤ x)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hA : x ≤ u + v) (hy : u ≤ y) (hz : v ≤ z)
    (hb : (y + z) / 2 ≤ b)
    (hmix : ((y + z) / 2) ^ 2 + (x - σ * (y - z)) ^ 2 ≤
        b ^ 2 + σ * (b - (y + z) / 2) ^ 2)
    (hprofile : B ^ 2 + σ * (B - (u + v) / 2) ^ 2 ≤
        ((u + v) / 2) ^ 2 + (x - σ * (u - v)) ^ 2) :
    B ≤ b := by
  have h4 : 4 * σ ^ 2 + 4 * σ ≤ 1 := by
    linarith only [hσ', mul_nonneg (sub_nonneg.mpr hσ')
      (show 0 ≤ 202 / 1000 + σ by positivity)]
  have hsum : 0 ≤ y + z - (u + v) := by linarith only [hy, hz]
  have haux : 4 * σ * x ≤ (1 - 4 * σ ^ 2) * (y + z + u + v) / 2 := by
    have hcmp : x ≤ (y + z + u + v) / 2 := by linarith only [hA, hy, hz]
    linarith only [mul_le_mul_of_nonneg_left hcmp (show 0 ≤ 4 * σ by positivity),
      mul_nonneg (show 0 ≤ 1 - (4 * σ ^ 2 + 4 * σ) by linarith only [h4])
        (hx.trans hcmp)]
  have hgrad : ((u + v) / 2) ^ 2 + (x - σ * (u - v)) ^ 2 ≤
      ((y + z) / 2) ^ 2 + (x - σ * (y - z)) ^ 2 := by
    have hyy := mul_self_le_mul_self hu hy
    have hzz := mul_self_le_mul_self hv hz
    linarith only [mul_nonneg (sq_nonneg σ) (sub_nonneg.mpr hyy),
      mul_nonneg (sq_nonneg σ) (sub_nonneg.mpr hzz),
      mul_le_mul_of_nonneg_right haux hsum,
      mul_nonneg (mul_nonneg hσ hx) (sub_nonneg.mpr hz)]
  have hall := (hprofile.trans hgrad).trans hmix
  by_contra h
  have hlt : b < B := lt_of_not_ge h
  have hb0 : 0 ≤ b := by linarith only [hu, hv, hy, hz, hb]
  have hgap : (b - (y + z) / 2) ^ 2 ≤ (B - (u + v) / 2) ^ 2 := by
    rw [sq, sq]
    exact mul_self_le_mul_self (sub_nonneg.mpr hb) (by linarith only [hlt, hy, hz])
  linarith only [hall, mul_le_mul_of_nonneg_left hgap hσ,
    mul_pos (sub_pos.mpr hlt) (show 0 < B + b by linarith only [hb0, hlt])]

/-! ## A neighborhood of a dictator -/

/-- A square-root chord estimate obtained by a single squaring. -/
private theorem one_chord {q u v : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    Real.sqrt q * Real.sqrt (1 - v) + (1 - Real.sqrt q) * u ≤
      Real.sqrt (q * (1 - v) + (1 - q) * u) := by
  have h : 0 ≤ q * (1 - v) + (1 - q) * u :=
    add_nonneg (mul_nonneg hq (sub_nonneg.mpr hv')) (mul_nonneg (sub_nonneg.mpr hq') hu)
  have hr : Real.sqrt q ≤ 1 := sq_order (by norm_num)
    (by rw [Real.sq_sqrt hq, one_pow]; exact hq')
  have hs : Real.sqrt (1 - v) ≤ 1 := sq_order (by norm_num)
    (by rw [Real.sq_sqrt (sub_nonneg.mpr hv'), one_pow]; linarith only [hv])
  apply sq_order (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt h]
  apply sub_nonneg.mp
  calc
    0 ≤ u * ((1 - Real.sqrt q) ^ 2 * (1 - u) +
        2 * Real.sqrt q * (1 - Real.sqrt q) * (1 - Real.sqrt (1 - v))) :=
      mul_nonneg hu (add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu'))
        (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hr)) (sub_nonneg.mpr hs)))
    _ = Real.sqrt q ^ 2 * Real.sqrt (1 - v) ^ 2 + (1 - Real.sqrt q ^ 2) * u -
        (Real.sqrt q * Real.sqrt (1 - v) + (1 - Real.sqrt q) * u) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hq, Real.sq_sqrt (sub_nonneg.mpr hv')]

/-- The pointwise inequality whose average gives equation (40). -/
theorem error_pair {p u v : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (Real.sqrt p + Real.sqrt (1 - p)) * Real.sqrt (1 - v) +
      (2 - (Real.sqrt p + Real.sqrt (1 - p))) * u ≤
    Real.sqrt ((1 - p) * (1 - v) + p * u) +
      Real.sqrt (p * (1 - v) + (1 - p) * u) := by
  have hl := one_chord (sub_nonneg.mpr hp') (show 1 - p ≤ 1 by linarith only [hp])
    hu hu' hv hv'
  rw [show 1 - (1 - p) = p by ring] at hl
  linarith only [hl, one_chord hp hp' hu hu' hv hv']

/-- The ratio R from the first three refined rows of cert16.py. -/
def smallR (a b c d e t : ℝ) : ℝ :=
  (1 - t) * (a / (1 - 19 / 20 * t) + b / (1 - t / 2) +
    c + d / (1 + 2 * t) + e / (1 + 40 * t)) / 100000

set_option maxHeartbeats 500000 in
/-- Exact rational checks for the three endpoint margins in Proposition 1. -/
theorem smallR_endpoints :
    2047 / 1000 < smallR 4773 47264 30263 101672 92747 (1/25) ∧
    2044 / 1000 < smallR 4788 47241 30443 101306 92404 (1/25) ∧
    2041 / 1000 < smallR 4810 47243 30589 100946 92061 (1/25) := by
  norm_num [smallR]

/-- The final strict comparison in Proposition 1. -/
theorem strict_gain {σ δ C Z L : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hC : 1 ≤ C) (hC2 : C ^ 2 = 1 + 2 * σ)
    (hZ : 2 * σ * δ < Z) (hgain : C * Z - 2 * (C - 1) * δ ≤ 2 * L - C) :
    C / 2 < L := by
  have hZ0 : 0 ≤ Z := le_trans (by positivity) hZ.le
  have hs : C - 1 ≤ σ := by linarith only [hC2, sq_nonneg (C - 1)]
  linarith only [hgain, hZ, mul_le_mul_of_nonneg_right hs hδ.le,
    mul_le_mul_of_nonneg_right hC hZ0]

end NoiseStability.Pair
