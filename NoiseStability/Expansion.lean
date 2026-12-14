import NoiseStability.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# First variation at zero flip probability

This proves (9) for each fixed finite cube. The derivative of the noise
average at flip probability zero is the unnormalized cube Laplacian.
At a zero of the indicator this gives the neighbor count. On the support
the power is differentiable and the contribution vanishes at scale p^α.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace NoiseStability
variable {n : ℕ}

private lemma bit_derivative (a b : Bool) :
    HasDerivAt (fun p : ℝ => bitWeight (1 - 2*p) a b)
      (if a = b then -1 else 1) 0 := by
  by_cases h : a = b
  · have he : (fun p : ℝ => bitWeight (1 - 2*p) a b) = fun p => 1 - p := by
      funext p
      rw [bitWeight, if_pos h]
      ring
    rw [he, if_pos h]
    exact (hasDerivAt_id' (0 : ℝ)).const_sub 1
  · have he : (fun p : ℝ => bitWeight (1 - 2*p) a b) = fun p => p := by
      funext p
      rw [bitWeight, if_neg h]
      ring
    rw [he, if_neg h]
    exact hasDerivAt_id' _

/-- In the i-th summand of the product rule all other coordinates must agree. -/
private lemma factor_erased (x y : Cube n) (i : Fin n) (w : ℝ) :
    ((∏ j ∈ (Finset.univ.erase i), bitWeight 1 (x j) (y j)) *
      (if x i = y i then (-1 : ℝ) else 1)) * w =
      (if y = Function.update x i (!x i) then w else 0) - (if y = x then w else 0) := by
  by_cases h : ∀ j : Fin n, j ≠ i → x j = y j
  · have hprod : (∏ j ∈ (Finset.univ.erase i), bitWeight 1 (x j) (y j)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      norm_num [bitWeight, h j (Finset.mem_erase.mp hj).1]
    have hflip : Function.update x i (!x i) ≠ x := by
      intro he
      have hi := congrFun he i
      rw [Function.update_self] at hi
      cases hxi : x i <;> simp [hxi] at hi
    rw [hprod, one_mul]
    by_cases hi : x i = y i
    · have hy : y = x := by
        funext j
        by_cases hj : j = i
        · subst j
          exact hi.symm
        · exact (h j hj).symm
      rw [if_pos hi, if_neg (show y ≠ Function.update x i (!x i) by
        rw [hy]; exact Ne.symm hflip), if_pos hy]
      ring
    · have hy : y = Function.update x i (!x i) := by
        funext j
        by_cases hj : j = i
        · subst j
          rw [Function.update_self]
          cases hxi : x i <;> cases hyi : y i <;> simp_all
        · rw [Function.update_of_ne hj]
          exact (h j hj).symm
      rw [if_neg hi, if_pos hy, if_neg (show y ≠ x by rw [hy]; exact hflip)]
      ring
  · push_neg at h
    obtain ⟨j, hj, hxy⟩ := h
    have hprod : (∏ k ∈ (Finset.univ.erase i), bitWeight 1 (x k) (y k)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      simp [bitWeight, hxy]
    have hyx : y ≠ x := fun he => hxy (congrFun he.symm j)
    have hy : y ≠ Function.update x i (!x i) := by
      intro he
      have he' := congrFun he j
      rw [Function.update_of_ne hj] at he'
      exact hxy he'.symm
    simp [hprod, hyx, hy]

private theorem kernel_term_derivative (f : Cube n → ℝ) (x y : Cube n) :
    HasDerivAt (fun p : ℝ => weight (1 - 2*p) x y * f y)
      (∑ i : Fin n,
        ((if y = Function.update x i (!x i) then f y else 0) - (if y = x then f y else 0))) 0 := by
  have h := HasDerivAt.finset_prod (u := Finset.univ)
    (f := fun i : Fin n => fun p : ℝ => bitWeight (1 - 2*p) (x i) (y i))
    (f' := fun i => if x i = y i then (-1 : ℝ) else 1)
    (fun i _ => bit_derivative (x i) (y i))
  refine (h.mul_const (f y)).congr_deriv ?_
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_zero, sub_zero, smul_eq_mul]
  exact factor_erased x y i (f y)

/-- First derivative of a noisy function, in the flip probability parameter. -/
theorem noise_derivative (f : Cube n → ℝ) (x : Cube n) :
    HasDerivAt (fun p : ℝ => noise (1 - 2*p) f x) (degree f x - n * f x) 0 := by
  have h := HasDerivAt.sum (u := Finset.univ)
    (A := fun y : Cube n => fun p : ℝ => weight (1 - 2*p) x y * f y)
    (A' := fun y => ∑ i : Fin n,
      ((if y = Function.update x i (!x i) then f y else 0) - (if y = x then f y else 0)))
    (fun y _ => kernel_term_derivative f x y)
  refine h.congr_deriv ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_sub_distrib, Fintype.sum_ite_eq']
  simp [degree, Finset.sum_sub_distrib, nsmul_eq_mul]

private theorem boundary_at_zero {f : Cube n → ℝ} (hf : Boolean f) {α : ℝ} (ha : 0 < α)
    {x : Cube n} (hx : f x = 0) :
    Tendsto (fun p : ℝ => ((noise (1 - 2*p) f x) ^ α - f x) / p^α)
      (𝓝[>] 0) (𝓝 ((degree f x)^α)) := by
  have h : Tendsto (fun p : ℝ => noise (1 - 2*p) f x / p)
      (𝓝[>] 0) (𝓝 (degree f x)) := by
    simpa only [zero_add, zero_mul, mul_zero, sub_zero, noise_one, hx, smul_eq_mul, div_eq_mul_inv,
      mul_comm] using (noise_derivative f x).tendsto_slope_zero_right
  refine (h.rpow_const (Or.inr ha.le)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with p (hp : 0 < p) (hp' : p < 1)
  have hnonneg := (noise_mem (show -1 ≤ 1 - 2*p by linarith)
      (by linarith) hf.mem x).1
  rw [hx, sub_zero, Real.div_rpow hnonneg hp.le]

private theorem boundary_at_one {f : Cube n → ℝ} {α : ℝ} (ha' : α < 1)
    {x : Cube n} (hx : f x = 1) :
    Tendsto (fun p : ℝ => ((noise (1 - 2*p) f x) ^ α - f x) / p^α)
      (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
  have h0 : noise (1 - 2*(0:ℝ)) f x ≠ 0 := by simp [noise_one, hx]
  have h := ((noise_derivative f x).rpow_const (p := α) (Or.inl h0)).tendsto_slope_zero_right
  have hpow : Tendsto (fun p : ℝ => p ^ (1-α)) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    have h' := ((Real.continuous_rpow_const (sub_nonneg.mpr ha'.le)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [Real.zero_rpow (sub_pos.mpr ha').ne'] using h'
  have hmul := h.mul hpow
  simp only [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
  simp only [zero_add, mul_zero, sub_zero, noise_one, hx, Real.one_rpow, smul_eq_mul,
    Real.rpow_sub hp, Real.rpow_one]
  field_simp

/-- Equation (9) of the paper. This is a one-sided limit through positive
flip probabilities, with the cube dimension fixed. -/
theorem first_variation {f : Cube n → ℝ} (hf : Boolean f) {α : ℝ}
    (ha : 0 < α) (ha' : α < 1) :
    Tendsto (fun p : ℝ => (score (fun t => t ^ α) (1-2*p) f - avg f) / p^α)
      (𝓝[>] 0) (𝓝 (boundary α f)) := by
  have h (x : Cube n) :
      Tendsto (fun p : ℝ => ((noise (1 - 2*p) f x)^α - f x) / p^α)
        (𝓝[>] 0) (𝓝 (if f x = 0 then (degree f x)^α else 0)) := by
    rcases hf x with hx | hx
    · rw [if_pos hx]
      exact boundary_at_zero hf ha hx
    · rw [if_neg (by rw [hx]; norm_num : f x ≠ 0)]
      exact boundary_at_one ha' hx
  have ht := tendsto_finset_sum (Finset.univ : Finset (Cube n)) (fun x _ => h x)
  refine (ht.div_const (Fintype.card (Cube n) : ℝ)).congr' ?_
  filter_upwards with p
  unfold score avg
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
  ring

end NoiseStability
