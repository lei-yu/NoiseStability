import NoiseStability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The scalar reverse hypercontractive estimate

For a nonnegative pair, normalize to (1+x, 1-x). A cubic lower bound
for the difference of negative powers controls the derivative of the
desired inequality. Continuity includes the case of one vanishing entry.
-/

noncomputable section
namespace NoiseStability.Reverse

open Set

set_option maxHeartbeats 1000000

private lemma from_zero {F : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hc : ContinuousOn F (Icc 0 x)) (hz : F 0 = 0)
    (hd : ∀ t, 0 < t → t < x → ∃ D, HasDerivAt F D t ∧ 0 ≤ D) :
    0 ≤ F x := by
  have hdiff : DifferentiableOn ℝ F (interior (Icc 0 x)) := by
    rw [interior_Icc]
    intro t ht
    obtain ⟨_, h, _⟩ := hd t ht.1 ht.2
    exact h.differentiableAt.differentiableWithinAt
  have hpos : ∀ t ∈ interior (Icc 0 x), 0 ≤ deriv F t := by
    rw [interior_Icc]
    intro t ht
    obtain ⟨_, h, hp⟩ := hd t ht.1 ht.2
    exact h.deriv.symm ▸ hp
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc hdiff hpos
  exact hz ▸ hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx

private lemma second_bound {d x : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) (hx' : x < 1) :
    2 * (1 + x^2) ≤ (1-x)^(-d-1) + (1+x)^(-d-1) := by
  have hu : 0 < 1-x := by linarith
  have hv : 0 < 1+x := by linarith
  have hab := Real.rpow_le_rpow_of_nonpos hu (show 1-x ≤ 1+x by linarith) (neg_nonpos.mpr hd)
  have hp : 1 ≤ (1-x)^(-d) * (1+x)^(-d) := by
    rw [← Real.mul_rpow hu.le hv.le]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (mul_pos hu hv)
      (by nlinarith [sq_nonneg x]) (neg_nonpos.mpr hd)
  have hs : 2 ≤ (1-x)^(-d) + (1+x)^(-d) := by
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    nlinarith only [hp, sq_nonneg ((1-x)^(-d) - (1+x)^(-d))]
  rw [Real.rpow_sub_one hu.ne', Real.rpow_sub_one hv.ne']
  field_simp
  rw [le_div_iff₀ (mul_pos hu hv)]
  nlinarith only [hs, mul_nonneg hx (sub_nonneg.mpr hab), sq_nonneg (x^2)]

private lemma cubic_bound {d x : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) (hx' : x < 1) :
    2*d*(x+x^3/3) ≤ (1-x)^(-d) - (1+x)^(-d) := by
  apply sub_nonneg.mp
  apply from_zero (F := fun t => (1-t)^(-d) - (1+t)^(-d) - 2*d*(t+t^3/3)) hx
  · have hu : ContinuousOn (fun t : ℝ => (1-t)^(-d)) (Icc 0 x) :=
      (continuousOn_const.sub (continuousOn_id' _)).rpow_const
        (fun t ht => Or.inl (by dsimp; linarith [ht.2]))
    have hv : ContinuousOn (fun t : ℝ => (1+t)^(-d)) (Icc 0 x) :=
      (continuousOn_const.add (continuousOn_id' _)).rpow_const
        (fun t ht => Or.inl (by dsimp; linarith [ht.1]))
    exact (hu.sub hv).sub (by fun_prop)
  · simp
  intro t ht htx
  have hu := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := -d)
    (Or.inl (by dsimp; linarith))
  have hv := ((hasDerivAt_id' t).const_add 1).rpow_const (p := -d)
    (Or.inl (by dsimp; linarith))
  have hw := ((hasDerivAt_id' t).add ((hasDerivAt_pow 3 t).div_const 3)).const_mul (2*d)
  refine ⟨_, (hu.sub hv).sub hw, ?_⟩
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_left (second_bound hd ht.le (htx.trans hx')) hd]

private lemma root_bound {d x s : ℝ} (hd : d ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hs : 0 < s) (hs' : s ≤ 1) (hsq : 1 - x^2/4 ≤ s^2) :
    ((1+s)/2)^(-d) / s ≤ 1 + x^2/3 := by
  have hL : 0 < (1+s)/2 := by positivity
  have hpow : ((1+s)/2)^(-d) ≤ s⁻¹ := by
    calc
      _ ≤ ((1+s)/2)^(-1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hL (by linarith) (by linarith)
      _ = ((1+s)/2)⁻¹ := by rw [Real.rpow_neg hL.le, Real.rpow_one]
      _ ≤ s⁻¹ := (inv_le_inv₀ hL hs).mpr (by linarith)
  refine (div_le_div_of_nonneg_right hpow hs.le).trans ?_
  rw [div_le_iff₀ hs, ← one_div, div_le_iff₀ hs]
  have hx2 : x^2 ≤ 1 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 1+x^2/3 by positivity),
    mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx2)]

private lemma slope_bound {ρ x : ℝ} (hr : ρ^2 ≤ 1/4) (hx : 0 ≤ x) (hx' : x < 1) :
    2*(ρ^2/2)*x*(((1+Real.sqrt (1-ρ^2*x^2))/2)^(-(ρ^2/2)) / Real.sqrt (1-ρ^2*x^2))
      ≤ (1-x)^(-(ρ^2/2)) - (1+x)^(-(ρ^2/2)) := by
  have hlow : 1-x^2/4 ≤ 1-ρ^2*x^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg x)]
  have hpos : 0 < 1-ρ^2*x^2 := by nlinarith
  have hs := Real.sqrt_pos.mpr hpos
  have hs' : Real.sqrt (1-ρ^2*x^2) ≤ 1 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    nlinarith only [mul_nonneg (sq_nonneg ρ) (sq_nonneg x)]
  have hs2 := hlow.trans_eq (Real.sq_sqrt hpos.le).symm
  have hu := root_bound (show ρ^2/2 ≤ 1 by linarith) hx hx'.le hs hs' hs2
  refine le_trans ?_ (cubic_bound (d := ρ^2/2) (by positivity) hx hx')
  convert mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*(ρ^2/2)*x by positivity) using 1
  ring

private lemma normalized {ρ x : ℝ} (hr : ρ^2 ≤ 1/4) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ((1+x)^(1-ρ^2/2:ℝ) + (1-x)^(1-ρ^2/2:ℝ))/2 ≤
      ((1+Real.sqrt (1-ρ^2*x^2))/2)^(1-ρ^2/2:ℝ) := by
  let p := 1-ρ^2/2
  have hp : 0 < p := by unfold p; linarith
  apply sub_nonneg.mp
  apply from_zero (F := fun t => ((1+Real.sqrt (1-ρ^2*t^2))/2)^p -
      ((1+t)^p + (1-t)^p)/2) hx
  · have hc : Continuous (fun t : ℝ => ((1+Real.sqrt (1-ρ^2*t^2))/2)^p) :=
      Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hp.le)
    have ha : Continuous (fun t : ℝ => (1+t)^p) :=
      Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hp.le)
    have hb : Continuous (fun t : ℝ => (1-t)^p) :=
      Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hp.le)
    exact (hc.sub ((ha.add hb).div_const 2)).continuousOn
  · norm_num
  intro t ht htx
  have ht' := htx.trans_le hx'
  have hpos : 0 < 1-ρ^2*t^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg t)]
  have hroot := (((hasDerivAt_pow 2 t).const_mul (ρ^2)).const_sub 1).sqrt hpos.ne'
  have hL := ((hroot.const_add 1).div_const 2).rpow_const (p := p)
    (Or.inl (by dsimp; positivity))
  have hu := ((hasDerivAt_id' t).const_add 1).rpow_const (p := p)
    (Or.inl (by dsimp; linarith))
  have hv := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := p)
    (Or.inl (by dsimp; linarith))
  refine ⟨_, hL.sub ((hu.add hv).div_const 2), ?_⟩
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, show p - 1 = -(ρ^2/2) by unfold p; ring]
  have hs := slope_bound hr ht.le ht'
  convert mul_nonneg (show 0 ≤ p/2 by positivity) (sub_nonneg.mpr hs) using 1
  ring

private lemma mixed_sq {ρ a b m x : ℝ}
    (hm : 0 ≤ m) (ha : a = m*(1+x)) (hb : b = m*(1-x))
    (hu : 0 ≤ (1+ρ)/2*a + (1-ρ)/2*b)
    (hv : 0 ≤ (1-ρ)/2*a + (1+ρ)/2*b) :
    ((Real.sqrt ((1+ρ)/2*a + (1-ρ)/2*b) + Real.sqrt ((1-ρ)/2*a + (1+ρ)/2*b))/2)^2 =
      m*((1+Real.sqrt (1-ρ^2*x^2))/2) := by
  let u := (1+ρ)/2*a + (1-ρ)/2*b
  let v := (1-ρ)/2*a + (1+ρ)/2*b
  have hsum : u+v = 2*m := by unfold u v; rw [ha, hb]; ring
  have hmul : u*v = m^2 * (1-ρ^2*x^2) := by unfold u v; rw [ha, hb]; ring
  have hroot : Real.sqrt u * Real.sqrt v = m*Real.sqrt (1-ρ^2*x^2) := by
    rw [← Real.sqrt_mul hu, hmul, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm]
  calc
    _ = ((Real.sqrt u)^2 + (Real.sqrt v)^2 + 2*(Real.sqrt u * Real.sqrt v))/4 := by
      change ((Real.sqrt u + Real.sqrt v)/2)^2 = _
      ring
    _ = _ := by rw [Real.sq_sqrt hu, Real.sq_sqrt hv, hroot, hsum]; ring

private lemma ordered_pair {ρ a b : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1/2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : b ≤ a) :
    ((a^(1-ρ^2/2:ℝ) + b^(1-ρ^2/2:ℝ))/2)^(1/(2*(1-ρ^2/2)):ℝ) ≤
      (Real.sqrt (((1+ρ)/2)*a + ((1-ρ)/2)*b) + Real.sqrt (((1-ρ)/2)*a + ((1+ρ)/2)*b))/2 := by
  have hr' : ρ^2 ≤ 1/4 := by nlinarith
  let p := 1-ρ^2/2
  have hp : 0 < p := by unfold p; linarith
  let m := (a+b)/2
  let x := (a-b)/(a+b)
  have hm : 0 ≤ m := by unfold m; positivity
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hle) (add_nonneg ha hb)
  have hx' : x ≤ 1 := div_le_one_of_le₀ (by linarith) (add_nonneg ha hb)
  have hmx : m*x = (a-b)/2 := by
    unfold m x
    by_cases h : a+b = 0
    · rw [h, show a-b = 0 by linarith]
      norm_num
    · field_simp; ring
  have hma : a = m*(1+x) := by rw [mul_add, mul_one, hmx]; unfold m; ring
  have hmb : b = m*(1-x) := by rw [mul_sub, mul_one, hmx]; unfold m; ring
  let L := (1+Real.sqrt (1-ρ^2*x^2))/2
  have hL : 0 ≤ L := by unfold L; positivity
  have hmean : (a^p + b^p)/2 ≤ (m*L)^p := by
    rw [hma, hmb, Real.mul_rpow hm (by linarith : 0 ≤ 1+x),
      Real.mul_rpow hm (by linarith : 0 ≤ 1-x), Real.mul_rpow hm hL, ← mul_add, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (normalized hr' hx hx') (Real.rpow_nonneg hm _)
  have hρ' : 0 ≤ 1-ρ := by linarith
  have hu : 0 ≤ (1+ρ)/2*a + (1-ρ)/2*b := by positivity
  have hv : 0 ≤ (1-ρ)/2*a + (1+ρ)/2*b := by positivity
  calc
    _ ≤ ((m*L)^p)^(1/(2*p):ℝ) :=
      Real.rpow_le_rpow (by positivity) hmean (by positivity)
    _ = Real.sqrt (m*L) := by
      rw [← Real.rpow_mul (mul_nonneg hm hL), Real.sqrt_eq_rpow,
        show p*(1/(2*p)) = 1/2 by field_simp; ring]
    _ ≤ _ := (Real.sqrt_le_left (by positivity)).mpr (mixed_sq hm hma hmb hu hv).symm.le

/-- The two-point reverse hypercontractive inequality at exponents
`1 - ρ² / 2` and `1 / 2`, valid for `0 < ρ ≤ 1 / 2`. -/
theorem two_point {ρ a b : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1/2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a^(1-ρ^2/2:ℝ) + b^(1-ρ^2/2:ℝ))/2)^(1/(2*(1-ρ^2/2)):ℝ) ≤
      (Real.sqrt (((1+ρ)/2)*a + ((1-ρ)/2)*b) + Real.sqrt (((1-ρ)/2)*a + ((1+ρ)/2)*b))/2 := by
  rcases le_total b a with h | h
  · exact ordered_pair hρ hr ha hb h
  · simpa only [add_comm, add_assoc, add_left_comm] using ordered_pair hρ hr hb ha h

end NoiseStability.Reverse
