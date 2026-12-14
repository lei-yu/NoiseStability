import NoiseStability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Two-point Hermite interpolation (Section 12.2)

We solve the four contact equations explicitly and prove a sign criterion
using the mean value theorem. For the residual R, the function
U(t) = t^(3/2) R''(t) has no three ordered arguments where its values
are respectively nonnegative, nonpositive and nonnegative. This also
handles the endpoint t = 0, where the first derivative can be singular.
-/

noncomputable section
open Set
namespace NoiseStability
namespace Hermite

/-- Four prescribed values and slopes, with no regularity assumptions. -/
theorem solve {p q : ℝ} (hp : 0 < p) (hpq : p < q) (F G : ℝ → ℝ) :
    ∃ A B C D : ℝ,
      F p = A - B * Real.sqrt p + C * p + D * p^2 ∧
      F q = A - B * Real.sqrt q + C * q + D * q^2 ∧
      G p + B / 2 * p ^ (-(1/2 : ℝ)) - C - 2*D*p = 0 ∧
      G q + B / 2 * q ^ (-(1/2 : ℝ)) - C - 2*D*q = 0 := by
  let u := Real.sqrt p
  let v := Real.sqrt q
  have hu : 0 < u := Real.sqrt_pos.2 hp
  have hq := hp.trans hpq
  have hv : 0 < v := Real.sqrt_pos.2 hq
  have hu2 : u ^ 2 = p := Real.sq_sqrt hp.le
  have hv2 : v ^ 2 = q := Real.sq_sqrt hq.le
  have huv : u < v := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hu.le hv.le)]
  let L := (q-p) * (u⁻¹ + v⁻¹) / 4 - (v-u)
  have hLpos : 0 < L := by
    have hL : L = (v-u)^3 / (4*u*v) := by
      dsimp only [L]
      rw [← hu2, ← hv2]
      field_simp
      ring
    rw [hL]
    exact div_pos (pow_pos (sub_pos.mpr huv) 3) (by positivity)
  let B := (F q - F p - (q-p) * (G p + G q) / 2) / L
  let D := (G q - G p + B / 2 * (v⁻¹ - u⁻¹)) / (2 * (q-p))
  let C := G p + B / 2 * u⁻¹ - 2 * D * p
  let A := F p + B * u - C * p - D * p ^ 2
  have hB : B * L = F q - F p - (q-p) * (G p + G q) / 2 :=
    div_mul_cancel₀ _ hLpos.ne'
  have hD : D * (2 * (q-p)) = G q - G p + B / 2 * (v⁻¹ - u⁻¹) :=
    div_mul_cancel₀ _ (by have : 0 < q-p := sub_pos.mpr hpq; positivity)
  have hCp : G p + B / 2 * u⁻¹ - C - 2*D*p = 0 := by
    dsimp only [C]
    ring
  have hCq : G q + B / 2 * v⁻¹ - C - 2*D*q = 0 := by linarith only [hD, hCp]
  refine ⟨A, B, C, D, ?_, ?_, ?_, ?_⟩
  · change F p = A - B * u + C * p + D * p^2
    dsimp only [A]
    ring
  · change F q = A - B * v + C * q + D * q^2
    dsimp only [A]
    dsimp only [L] at hB
    have hsum : G p + G q = 2*C + 2*D*(p+q) - B/2*(u⁻¹ + v⁻¹) := by
      linarith only [hCp, hCq]
    calc
      F q = (F q - F p - (q-p) * (G p + G q) / 2) + F p + (q-p) * (G p + G q) / 2 := by ring
      _ = _ := by rw [← hB, hsum]; ring
  · rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow]
    exact hCp
  · rw [Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow]
    exact hCq

private def PosDiff (f g : ℝ → ℝ) : Prop := ∀ t, 0 < t → HasDerivAt f (g t) t

private theorem secant {f g : ℝ → ℝ} (hd : PosDiff f g) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hc : ContinuousOn f (Icc a b)) :
    ∃ c ∈ Ioo a b, g c = (f b - f a) / (b - a) :=
  exists_hasDerivAt_eq_slope f g hab hc (fun t ht => hd t (ha.trans_lt ht.1))

private theorem posSecant {f g : ℝ → ℝ} (hd : PosDiff f g) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∃ c ∈ Ioo a b, g c = (f b - f a) / (b - a) :=
  secant hd ha.le hab fun t ht => (hd t (ha.trans_le ht.1)).continuousAt.continuousWithinAt

/-- A mean value argument for two double zeros. -/
private theorem signCriterion {f g h : ℝ → ℝ} {p q : ℝ}
    (hc : Continuous f) (hd : PosDiff f g) (hd' : PosDiff g h)
    (hp : 0 < p) (hpq : p < q) (fp : f p = 0) (fq : f q = 0)
    (gp : g p = 0) (gq : g q = 0)
    (shape : ∀ x y z, 0 < x → x < y → y < z → 0 ≤ h x → h y ≤ 0 → 0 ≤ h z → False) :
    ∀ t, 0 ≤ t → t ≠ p → t ≠ q → f t < 0 := by
  have impossible : ∀ a b c d, 0 < a → a < b → b < c → c < d →
      g a ≤ g b → g c ≤ g b → g c ≤ g d → False := by
    intro a b c d ha hab hbc hcd gab gbc gcd
    obtain ⟨x, hx, ex⟩ := posSecant hd' ha hab
    obtain ⟨y, hy, ey⟩ := posSecant hd' (ha.trans hab) hbc
    obtain ⟨z, hz, ez⟩ := posSecant hd' ((ha.trans hab).trans hbc) hcd
    refine shape x y z (ha.trans hx.1) (hx.2.trans hy.1) (hy.2.trans hz.1) ?_ ?_ ?_
    · rw [ex]
      exact div_nonneg (sub_nonneg.mpr gab) (sub_nonneg.mpr hab.le)
    · rw [ey]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr gbc) (sub_nonneg.mpr hbc.le)
    · rw [ez]
      exact div_nonneg (sub_nonneg.mpr gcd) (sub_nonneg.mpr hcd.le)
  obtain ⟨r, hr, er⟩ := posSecant hd hp hpq
  rw [fp, fq, sub_self, zero_div] at er
  intro t ht tp tq
  by_contra! hf
  rcases lt_or_gt_of_ne tp with htp | hpt
  · obtain ⟨a, ha, ea⟩ := secant hd ht htp hc.continuousOn
    have ga : g a ≤ 0 := by
      rw [ea, fp]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hf) (sub_nonneg.mpr htp.le)
    exact impossible a p r q (ht.trans_lt ha.1) ha.2 hr.1 hr.2
      (by rwa [gp]) (by rw [er, gp]) (by rw [er, gq])
  rcases lt_or_gt_of_ne tq with htq | hqt
  · obtain ⟨a, ha, ea⟩ := posSecant hd hp hpt
    obtain ⟨b, hb, eb⟩ := posSecant hd (hp.trans hpt) htq
    have ga : 0 ≤ g a := by
      rw [ea, fp]
      exact div_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hpt.le)
    have gb : g b ≤ 0 := by
      rw [eb, fq]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hf) (sub_nonneg.mpr htq.le)
    exact impossible p a b q hp ha.1 (ha.2.trans hb.1) hb.2
      (by rwa [gp]) (gb.trans ga) (by rwa [gq])
  · obtain ⟨a, ha, ea⟩ := posSecant hd (hp.trans hpq) hqt
    have ga : 0 ≤ g a := by
      rw [ea, fq]
      exact div_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hqt.le)
    exact impossible p r q a hp hr.1 hr.2 ha.1
      (by rw [gp, er]) (by rw [gq, er]) (by rwa [gq])

private theorem twoRoots {f g h : ℝ → ℝ} {p q : ℝ}
    (hd : PosDiff f g) (hd' : PosDiff g h)
    (hp : 0 < p) (hpq : p < q) (fp : f p = 0) (fq : f q = 0)
    (gp : g p = 0) (gq : g q = 0) :
    ∃ x y, 0 < x ∧ x < y ∧ h x = 0 ∧ h y = 0 := by
  obtain ⟨r, hr, er⟩ := posSecant hd hp hpq
  rw [fp, fq, sub_self, zero_div] at er
  obtain ⟨x, hx, ex⟩ := posSecant hd' hp hr.1
  obtain ⟨y, hy, ey⟩ := posSecant hd' (hp.trans hr.1) hr.2
  exact ⟨x, y, hp.trans hx.1, hx.2.trans hy.1,
    by rw [ex, er, gp, sub_self, zero_div], by rw [ey, gq, er, sub_self, zero_div]⟩

private def first (α x : ℝ) : ℝ :=
  if α = 1 then Real.log x + 1 else (α * x ^ (α - 1) - 1) / (α - 1)

private theorem tsallisContinuous {α : ℝ} (hα : 0 < α) : Continuous (tsallis α) := by
  by_cases h : α = 1
  · simp only [show tsallis α = (fun t => t * Real.log t) from
      funext (fun t => if_pos h)]
    exact Real.continuous_mul_log
  · have hfun : tsallis α = (fun t => (t ^ α - t) / (α - 1)) :=
      funext (fun t => if_neg h)
    rw [hfun]
    exact ((Real.continuous_rpow_const hα.le).sub continuous_id).div_const _

private theorem tsallisFirst (α : ℝ) : PosDiff (tsallis α) (first α) := by
  intro t ht
  by_cases h : α = 1
  · have hfun : tsallis α = (fun t => t * Real.log t) := funext (fun t => if_pos h)
    rw [hfun, first, if_pos h]
    exact Real.hasDerivAt_mul_log ht.ne'
  · have hfun : tsallis α = (fun t => (t ^ α - t) / (α - 1)) :=
      funext (fun t => if_neg h)
    rw [hfun, first, if_neg h]
    exact ((Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).sub
      (hasDerivAt_id' t)).div_const _

private theorem tsallisSecond (α : ℝ) :
    PosDiff (first α) (fun t => α * t ^ (α - 2)) := by
  intro t ht
  by_cases h : α = 1
  · subst α
    have hfun : first 1 = (fun t => Real.log t + 1) := funext (fun _ => if_pos rfl)
    dsimp only
    rw [hfun, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg ht.le,
      Real.rpow_one, one_mul]
    exact (Real.hasDerivAt_log ht.ne').add_const _
  · have hfun : first α = (fun t => (α * t ^ (α - 1) - 1) / (α - 1)) :=
      funext (fun t => if_neg h)
    rw [hfun]
    have d := (((Real.hasDerivAt_rpow_const (p := α-1) (Or.inl ht.ne')).const_mul
      α).sub_const 1).div_const (α-1)
    rw [show α - 1 - 1 = α - 2 by ring] at d
    have he : α * ((α - 1) * t ^ (α - 2)) / (α - 1) = α * t ^ (α - 2) := by
      apply (div_eq_iff (sub_ne_zero.mpr h)).2
      ring
    rw [he] at d
    exact d

private def residual (α A B C D t : ℝ) :=
  tsallis α t - (A - B * Real.sqrt t + C*t + D*t^2)

private def slopeR (α B C D t : ℝ) :=
  first α t + B / 2 * t ^ (-(1/2 : ℝ)) - C - 2*D*t

private def curvature (α B D t : ℝ) :=
  α * t ^ (α - 2) - B / 4 * t ^ (-(3/2 : ℝ)) - 2*D

private theorem residualContinuous {α : ℝ} (hα : 0 < α) (A B C D : ℝ) :
    Continuous (residual α A B C D) := by
  unfold residual
  exact (tsallisContinuous hα).sub
    (((continuous_const.sub (continuous_const.mul Real.continuous_sqrt)).add
    (continuous_const.mul continuous_id)).add (continuous_const.mul (continuous_id.pow 2)))

private theorem residualFirst (α A B C D : ℝ) :
    PosDiff (residual α A B C D) (slopeR α B C D) := by
  intro t ht
  have hs : HasDerivAt Real.sqrt ((1/2 : ℝ) * t ^ (-(1/2 : ℝ))) t := by
    rw [show Real.sqrt = (fun x : ℝ => x ^ (1/2 : ℝ)) from funext Real.sqrt_eq_rpow]
    have h := Real.hasDerivAt_rpow_const (p := 1/2) (Or.inl ht.ne')
    rw [show (1/2 : ℝ) - 1 = -(1/2 : ℝ) by norm_num] at h
    exact h
  have d := (tsallisFirst α t ht).sub
    ((((hs.const_mul B).const_sub A).add ((hasDerivAt_id' t).const_mul C)).add
      ((hasDerivAt_pow 2 t).const_mul D))
  have h : slopeR α B C D t =
      first α t - ((-(B * ((1/2 : ℝ) * t ^ (-(1/2 : ℝ)))) + C * 1)
        + D * ((↑(2 : ℕ) : ℝ) * t ^ (2 - 1 : ℕ))) := by
    unfold slopeR
    norm_num
    ring
  rw [h]
  exact d

private theorem residualSecond (α B C D : ℝ) :
    PosDiff (slopeR α B C D) (curvature α B D) := by
  intro t ht
  have h := Real.hasDerivAt_rpow_const (p := -(1/2 : ℝ)) (Or.inl ht.ne')
  rw [show -(1/2 : ℝ) - 1 = -(3/2 : ℝ) by norm_num] at h
  have d := (((tsallisSecond α t ht).add (h.const_mul (B/2))).sub_const C).sub
    ((hasDerivAt_id' t).const_mul (2*D))
  have e : curvature α B D t =
      α * t ^ (α - 2) + B / 2 * (-(1/2 : ℝ) * t ^ (-(3/2 : ℝ))) - 2*D * 1 := by
    unfold curvature
    ring
  rw [e]
  exact d

/-- The scaled curvature extends continuously to zero. -/
private def scaled (α B D t : ℝ) :=
  α * t ^ (α - 1/2) - B / 4 - (2*D) * t ^ (3/2 : ℝ)

private theorem scaled_eq {t : ℝ} (ht : 0 < t) (α B D : ℝ) :
    scaled α B D t = t ^ (3/2 : ℝ) * curvature α B D t := by
  have h1 : t ^ (3/2 : ℝ) * t ^ (α - 2) = t ^ (α - 1/2) := by
    rw [← Real.rpow_add ht, show 3/2 + (α - 2) = α - 1/2 by ring]
  have h2 : t ^ (3/2 : ℝ) * t ^ (-(3/2 : ℝ)) = 1 := by
    rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  unfold scaled curvature
  linarith only [congrArg (fun u : ℝ => α*u) h1, congrArg (fun u : ℝ => B*u) h2]

private def falling (α D t : ℝ) := α * (α - 1/2) - 3*D * t ^ (2 - α)

private theorem scaledDiff (α B D : ℝ) :
    PosDiff (scaled α B D) (fun t => t ^ (α - 3/2) * falling α D t) := by
  intro t ht
  have h := Real.hasDerivAt_rpow_const (p := α-1/2) (Or.inl ht.ne')
  have k := Real.hasDerivAt_rpow_const (p := 3/2) (Or.inl ht.ne')
  rw [show α - 1/2 - 1 = α - 3/2 by ring] at h
  rw [show (3/2 : ℝ) - 1 = 1/2 by norm_num] at k
  have e : t ^ (α - 3/2) * falling α D t =
      α * ((α - 1/2) * t ^ (α - 3/2)) - (2*D) * (3/2 * t ^ (1/2 : ℝ)) := by
    have e' : t ^ (α - 3/2) * t ^ (2 - α) = t ^ (1/2 : ℝ) := by
      rw [← Real.rpow_add ht, show (α - 3/2) + (2 - α) = 1/2 by ring]
    unfold falling
    rw [← e']
    ring
  dsimp only
  rw [e]
  exact ((h.const_mul α).sub_const (B/4)).sub (k.const_mul (2*D))

private theorem noValley {α B D x y z : ℝ} (ha : 1/2 < α) (hb : α < 2) (hd : 0 < D)
    (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z)
    (ex : 0 ≤ scaled α B D x) (ey : scaled α B D y ≤ 0) (ez : 0 ≤ scaled α B D z) :
    False := by
  have hc : Continuous (scaled α B D) :=
    ((continuous_const.mul (Real.continuous_rpow_const (sub_nonneg.mpr ha.le))).sub
      continuous_const).sub (continuous_const.mul
      (Real.continuous_rpow_const (show (0 : ℝ) ≤ 3/2 by norm_num)))
  obtain ⟨u, hu, eu⟩ := secant (scaledDiff α B D) hx hxy hc.continuousOn
  obtain ⟨v, hv, ev⟩ := secant (scaledDiff α B D) (hx.trans hxy.le) hyz hc.continuousOn
  have hu0 := hx.trans_lt hu.1
  have huv := hu.2.trans hv.1
  have hv0 := hu0.trans huv
  have hu' : falling α D u ≤ 0 := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hu0 (α - 3/2))
    rw [mul_zero, eu]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ey.trans ex)) (sub_nonneg.mpr hxy.le)
  have hv' : 0 ≤ falling α D v := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hv0 (α - 3/2))
    rw [mul_zero, ev]
    exact div_nonneg (sub_nonneg.mpr (ey.trans ez)) (sub_nonneg.mpr hyz.le)
  have hf : falling α D v < falling α D u := by
    unfold falling
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow hu0.le huv (sub_pos.mpr hb)) (by positivity)) _
  exact (not_lt_of_ge (hu'.trans hv')) hf

private theorem coefficients {α B D x y : ℝ} (ha : 1/2 < α) (hb : α < 2)
    (hx : 0 < x) (hxy : x < y)
    (ex : curvature α B D x = 0) (ey : curvature α B D y = 0) :
    0 < B ∧ 0 < D := by
  have sx : scaled α B D x = 0 := by rw [scaled_eq hx, ex, mul_zero]
  have sy : scaled α B D y = 0 := by rw [scaled_eq (hx.trans hxy), ey, mul_zero]
  have hd : 0 < D := by
    by_contra! hD
    have h1 := mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow hx.le hxy (sub_pos.mpr ha)) (show 0 < α by linarith)
    have h2 := mul_le_mul_of_nonpos_left
      (Real.rpow_lt_rpow hx.le hxy (show (0 : ℝ) < 3/2 by norm_num)).le
      (show 2*D ≤ 0 by linarith)
    unfold scaled at sx sy
    linarith only [sx, sy, h1, h2]
  refine ⟨?_, hd⟩
  by_contra! hB
  have h0 : 0 ≤ scaled α B D 0 := by
    unfold scaled
    rw [Real.zero_rpow (sub_pos.mpr ha).ne',
      Real.zero_rpow (show (3/2 : ℝ) ≠ 0 by norm_num)]
    linarith only [hB]
  exact noValley ha hb hd le_rfl hx hxy h0 sx.le sy.ge

/-- The Hermite polynomial is a strict majorant away from its contacts. -/
theorem strict {α p q : ℝ} (ha : 1/2 < α) (hb : α < 2)
    (hp : 0 < p) (hpq : p < q) :
    ∃ A B C D : ℝ, 0 < B ∧ 0 < D ∧
      (∀ t : ℝ, 0 ≤ t → t ≠ p → t ≠ q →
        tsallis α t < A - B * Real.sqrt t + C*t + D*t^2) ∧
      tsallis α p = A - B * Real.sqrt p + C*p + D*p^2 ∧
      tsallis α q = A - B * Real.sqrt q + C*q + D*q^2 := by
  obtain ⟨A, B, C, D, fp, fq, gp, gq⟩ := solve hp hpq (tsallis α) (first α)
  have rp : residual α A B C D p = 0 := sub_eq_zero.mpr fp
  have rq : residual α A B C D q = 0 := sub_eq_zero.mpr fq
  have dr := residualFirst α A B C D
  have ddr := residualSecond α B C D
  obtain ⟨x, y, hx, hxy, ex, ey⟩ := twoRoots dr ddr hp hpq rp rq gp gq
  obtain ⟨hB, hD⟩ := coefficients ha hb hx hxy ex ey
  refine ⟨A, B, C, D, hB, hD, ?_, fp, fq⟩
  intro t ht tp tq
  apply sub_neg.mp
  refine signCriterion (residualContinuous (by linarith : 0 < α) A B C D) dr ddr
    hp hpq rp rq gp gq ?_ t ht tp tq
  intro a b c ha' hab hbc ea eb ec
  have hb' := ha'.trans hab
  have hc' := hb'.trans hbc
  refine noValley (B := B) ha hb hD ha'.le hab hbc ?_ ?_ ?_
  · rw [scaled_eq ha']
    exact mul_nonneg (Real.rpow_nonneg ha'.le _) ea
  · rw [scaled_eq hb']
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hb'.le _) eb
  · rw [scaled_eq hc']
    exact mul_nonneg (Real.rpow_nonneg hc'.le _) ec

end Hermite

/-- Lemma 12. The same proof works at the logarithmic order α = 1. -/
theorem two_contact {α p q : ℝ} (hα : 1/2 < α) (hα₂ : α < 2)
    (hp : 0 < p) (hpq : p < q) : Majorant α p q := by
  obtain ⟨A, B, C, D, hB, hD, h, ep, eq⟩ := Hermite.strict hα hα₂ hp hpq
  refine ⟨A, B, C, D, hB, hD, ?_, ep, eq⟩
  intro t ht _
  by_cases tp : t = p
  · subst t
    exact ep.le
  by_cases tq : t = q
  · subst t
    exact eq.le
  exact (h t ht tp tq).le

end NoiseStability
