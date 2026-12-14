import NoiseStability.Certificates
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Real soundness of the Section 11 control certificates

This file proves the curvature-factor inequality of mark 18 for every
nonnegative partition of unity on the controls. In particular, this is
uniform in the weights used to evaluate any one cubic B-spline, the
interpolation parameter of the tables, and the real argument of Q.
The knot check is also interpreted over the reals for the central margin.

The proof is independent of the supplementary mesh replay. The constants
are the declared rational bounds, including the 6 digits after the point.
-/

noncomputable section
namespace NoiseStability.Certificates
open scoped BigOperators

set_option maxHeartbeats 2000000

/-- A cubic in homogeneous coordinates, starting with the coefficient of v³. -/
def Cubic.value (p : Cubic) (u v : ℝ) : ℝ :=
  (p.c₀ : ℝ)*v^3 + (p.c₁ : ℝ)*u*v^2 + (p.c₂ : ℝ)*u^2*v + (p.c₃ : ℝ)*u^3

def Sextic.value (p : Sextic) (u v : ℝ) : ℝ :=
  (p.c₀ : ℝ)*v^6 + (p.c₁ : ℝ)*u*v^5 + (p.c₂ : ℝ)*u^2*v^4 +
  (p.c₃ : ℝ)*u^3*v^3 + (p.c₄ : ℝ)*u^4*v^2 + (p.c₅ : ℝ)*u^5*v + (p.c₆ : ℝ)*u^6

theorem product_value (x y : Cubic) (u v : ℝ) :
    (product x y).value u v = x.value u v * y.value u v := by
  unfold Sextic.value product Cubic.value
  push_cast
  ring

theorem combine_value (A B C : Int) (x y z : Sextic) (u v : ℝ) :
    (combine A B C x y z).value u v =
      (A:ℝ) * x.value u v + (B:ℝ) * y.value u v + (C:ℝ) * z.value u v := by
  unfold Sextic.value combine
  push_cast
  ring

theorem left_value (p : Sextic) (u v : ℝ) :
    (leftHalf p).value u v = p.value u (u+2*v) := by
  unfold Sextic.value leftHalf
  push_cast
  ring

theorem swap_value (p : Sextic) (u v : ℝ) :
    (swap p).value u v = p.value v u := by
  unfold Sextic.value swap
  ring

theorem right_value (p : Sextic) (u v : ℝ) :
    (rightHalf p).value u v = p.value (2*u+v) v := by
  rw [rightHalf, swap_value, left_value, swap_value, add_comm v (2*u)]

theorem coeff_nonneg (p : Sextic) (hp : p.ok = true) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ p.value u v := by
  simp only [Sextic.ok, Bool.and_eq_true, decide_eq_true_eq] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩
  unfold Sextic.value
  positivity

/-- Both subintervals are needed. The equality case u = v is covered too. -/
theorem covers_sound (n : Nat) (p : Sextic) (hp : covers n p = true)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ p.value u v := by
  induction n generalizing p u v with
  | zero => exact coeff_nonneg p hp hu hv
  | succ n ih =>
    simp only [covers, Bool.or_eq_true, Bool.and_eq_true] at hp
    rcases hp with hp | ⟨hl,hr⟩
    · exact coeff_nonneg p hp hu hv
    rcases le_total u v with huv | hvu
    · have h := ih _ hl u ((v-u)/2) hu (by linarith)
      rw [left_value, show u + 2 * ((v-u)/2) = v by ring] at h
      exact h
    · have h := ih _ hr ((u-v)/2) v (by linarith) hv
      rw [right_value, show 2 * ((u-v)/2) + v = u by ring] at h
      exact h

/-- The output of the normalized second derivative calculation in §11. -/
def Q (k y : ℝ) : ℝ := (1-k)*y^2*(3-k*y)/(1-k*y)^3

theorem denom_value (K : Int) (y : ℝ) :
    (denom K).value y (1-y) = 1000000 * (1 - (K:ℝ)/100*y)^3 := by
  unfold Cubic.value denom
  push_cast
  ring

theorem numer_value (K : Int) (y : ℝ) :
    (numer K).value y (1-y) =
      1000000 * (1-(K:ℝ)/100)*y^2*(3-(K:ℝ)/100*y) := by
  unfold Cubic.value numer
  push_cast
  ring

theorem q_relation {K : Int} (h₁ : 0 < K) (h₂ : K < 100)
    {y : ℝ} (hy : y ≤ 1) :
    0 < (denom K).value y (1-y) ∧
    (numer K).value y (1-y) = (denom K).value y (1-y) * Q ((K:ℝ)/100) y := by
  have hK : (0:ℝ) < K := by exact_mod_cast h₁
  have hK' : (K:ℝ) < 100 := by exact_mod_cast h₂
  have hp : 0 < 1 - (K:ℝ)/100*y := by
    linarith [mul_le_mul_of_nonneg_left hy hK.le]
  rw [denom_value, numer_value]
  constructor
  · positivity
  · unfold Q
    generalize (K:ℝ) / 100 = k at hp ⊢
    field_simp [hp.ne']
    ring

/-- The accepted integer polynomial controls the real curvature factor,
after multiplying by the shared positive scale 2*d*10^11. -/
theorem control_sound {d K H bound a b : Int} (hK : 0 < K) (hKH : K < H)
    (hH : H < 100) (hc : controlOK d K H bound a b = true)
    {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    2 * (d:ℝ) * (unitScale:ℝ) * ((bound:ℝ)/1000000) ≤
      2 * (d:ℝ) * (unitScale:ℝ) +
      (a:ℝ)*Q ((K:ℝ)/100) y + (b:ℝ)*Q ((H:ℝ)/100) y := by
  obtain ⟨hk,ek⟩ := q_relation hK (hKH.trans hH) hy'
  obtain ⟨hh,eh⟩ := q_relation (hK.trans hKH) hH hy'
  unfold controlOK at hc
  have hw := covers_sound _ _ hc y (1-y) hy (sub_nonneg.mpr hy')
  rw [combine_value, product_value, product_value, product_value, ek, eh] at hw
  push_cast at hw
  let C := 1000000 * (denom K).value y (1-y) * (denom H).value y (1-y)
  have hC : 0 < C := by unfold C; positivity
  apply le_of_mul_le_mul_left _ hC
  apply sub_nonneg.mp
  unfold C
  convert hw using 1
  ring

def lerp (x y t : ℝ) : ℝ := (1-t)*x + t*y

def parameter (s t : Table) (d : Int) (w : ℝ) : ℝ :=
  lerp s.label t.label w / (d:ℝ)

def entry (a : Row → Int) (r : Row × Row) (w : ℝ) : ℝ :=
  lerp (a r.1) (a r.2) w / (unitScale:ℝ)

/-- Convert the three integer Bernstein inequalities to the pointwise
quadratic inequality for every real interpolation parameter. -/
theorem row_sound {d K H bound : Int} (hd : 0 < d) (hK : 0 < K)
    (hKH : K < H) (hH : H < 100) {s t : Table} {r : Row × Row}
    (hc : rowOK (controlOK d K H bound) s.label t.label r.1 r.2 = true)
    {w y : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (bound:ℝ)/1000000 ≤ 1 + parameter s t d w *
      (entry Row.a₁ r w * Q ((K:ℝ)/100) y + entry Row.a₂ r w * Q ((H:ℝ)/100) y) := by
  simp only [rowOK, Bool.and_eq_true] at hc
  rcases hc with ⟨⟨l,m⟩,r'⟩
  have left := control_sound hK hKH hH l hy hy'
  have mid := control_sound hK hKH hH m hy hy'
  have right := control_sound hK hKH hH r' hy hy'
  push_cast at left mid right
  have hc₀ := mul_le_mul_of_nonneg_left left (sq_nonneg (1-w))
  have hc₁ := mul_le_mul_of_nonneg_left mid
    (show (0:ℝ) ≤ 2*w*(1-w) from mul_nonneg (by positivity) (sub_nonneg.mpr hw'))
  have hc₂ := mul_le_mul_of_nonneg_left right (sq_nonneg w)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hu : (0:ℝ) < unitScale := by norm_num [unitScale]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 * (d:ℝ) * (unitScale:ℝ) by positivity)
  unfold parameter entry lerp
  convert add_le_add (add_le_add hc₀ hc₁) hc₂ using 1
  · ring
  · field_simp [hd'.ne',hu.ne']
    ring

/-- The two profiles may use any common nonnegative weights of sum one.
The spline basis at a fixed mean is one such choice. -/
def weighted {ι : Type*} [Fintype ι] (c : ι → Row × Row) (ω : ι → ℝ)
    (a : Row → Int) (w : ℝ) : ℝ := ∑ i, ω i * entry a (c i) w

theorem family_sound {d K H bound : Int} {tables : List Table}
    (hf : familyOK tables d K H bound = true)
    {s t : Table} (hst : (s,t) ∈ tables.zip tables.tail)
    {ι : Type*} [Fintype ι] (c : ι → Row × Row) (ω : ι → ℝ)
    (hc : ∀ i, c i ∈ s.rows.zip t.rows) (hω : ∀ i, 0 ≤ ω i) (hω' : ∑ i, ω i = 1)
    {w y : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (bound:ℝ)/1000000 ≤ 1 + parameter s t d w *
      (weighted c ω Row.a₁ w * Q ((K:ℝ)/100) y + weighted c ω Row.a₂ w * Q ((H:ℝ)/100) y) := by
  simp only [familyOK, Bool.and_eq_true, decide_eq_true_eq] at hf
  rcases hf with ⟨⟨⟨⟨hd,hK⟩,hKH⟩,hH⟩,hall⟩
  have hs : spanOK (controlOK d K H bound) s t = true := List.all_eq_true.mp hall _ hst
  simp only [spanOK, Bool.and_eq_true] at hs
  have hrow (i : ι) : rowOK (controlOK d K H bound) s.label t.label
      (c i).1 (c i).2 = true := List.all_eq_true.mp hs.2 _ (hc i)
  calc
    (bound:ℝ)/1000000 = ∑ i, ω i * ((bound:ℝ)/1000000) := by
      rw [← Finset.sum_mul, hω', one_mul]
    _ ≤ ∑ i, ω i * (1 + parameter s t d w *
          (entry Row.a₁ (c i) w * Q ((K:ℝ)/100) y +
           entry Row.a₂ (c i) w * Q ((H:ℝ)/100) y)) := by
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (row_sound (s := s) (t := t) (r := c i) hd hK hKH hH (hrow i) hw hw' hy hy') (hω i))
    _ = (∑ i, ω i) + parameter s t d w *
          (weighted c ω Row.a₁ w * Q ((K:ℝ)/100) y +
           weighted c ω Row.a₂ w * Q ((H:ℝ)/100) y) := by
      unfold weighted
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hω']

theorem k_curvature {s t : Table} (hst : (s,t) ∈ kTables.zip kTables.tail)
    {ι : Type*} [Fintype ι] (c : ι → Row × Row) (ω : ι → ℝ)
    (hc : ∀ i, c i ∈ s.rows.zip t.rows) (hω : ∀ i, 0 ≤ ω i) (hω' : ∑ i, ω i = 1)
    {w y : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (108316:ℝ)/1000000 ≤ 1 + parameter s t 1000 w *
      (weighted c ω Row.a₁ w * Q (30/100) y + weighted c ω Row.a₂ w * Q (85/100) y) := by
  simpa only [Int.cast_ofNat] using family_sound k_coefficients hst c ω hc hω hω' hw hw' hy hy'

theorem g_curvature {s t : Table} (hst : (s,t) ∈ gTables.zip gTables.tail)
    {ι : Type*} [Fintype ι] (c : ι → Row × Row) (ω : ι → ℝ)
    (hc : ∀ i, c i ∈ s.rows.zip t.rows) (hω : ∀ i, 0 ≤ ω i) (hω' : ∑ i, ω i = 1)
    {w y : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (113888:ℝ)/1000000 ≤ 1 + parameter s t 100000 w *
      (weighted c ω Row.a₁ w * Q (50/100) y + weighted c ω Row.a₂ w * Q (94/100) y) := by
  simpa only [Int.cast_ofNat] using family_sound g_coefficients hst c ω hc hω hω' hw hw' hy hy'

/-! ### The strict central margin -/

theorem center_margin {N J m d : ℝ} (hp : 0 < N) (hj : 0 < J)
    (hm : 0 < m) (hd : 0 < d)
    (h : d*J*J < 4*m*N*N + 4*d*N*J) :
    1 / (2*(1+Real.sqrt (1+m/d))) < N/J := by
  let B := N/J
  let r := Real.sqrt (1+m/d)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = 1+m/d := Real.sq_sqrt (by positivity)
  have hb : 0 < B := div_pos hp hj
  have ht : 1 < 4*(m/d)*B^2 + 4*B := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ d*J*J by positivity)
    rw [mul_one]
    refine lt_of_lt_of_eq h ?_
    unfold B
    field_simp [hd.ne',hj.ne']
    ring
  change 1 / (2*(1+r)) < B
  rw [div_lt_iff₀ (by positivity : 0 < 2*(1+r))]
  by_contra! hc
  have ha : 0 ≤ 1 - 2*B - 2*r*B := by linarith
  have hplus : 0 ≤ 1 - 2*B + 2*r*B := by linarith [mul_nonneg hr hb.le]
  have hprod := mul_nonneg ha hplus
  rw [show (1 - 2*B - 2*r*B) * (1 - 2*B + 2*r*B) =
        1 - 4*B + 4*B^2 - 4*r^2*B^2 by ring, hr2] at hprod
  linarith only [hprod,ht]

/-- Interpretation of the central three controls in every accepted table. -/
theorem knot_center {ts : List Table} {labels : List Int} {d : Int}
    (hk : knotsOK ts labels d = true) {t : Table} (ht : t ∈ ts) :
    ∃ x y z rest, t.rows.drop 14 = x :: y :: z :: rest ∧
      x.a₁ + 4*y.a₁ + z.a₁ = 0 ∧ x.a₂ + 4*y.a₂ + z.a₂ = 0 ∧
      1 / (2*(1+Real.sqrt (1+(t.label:ℝ)/d))) <
        ((x.b + 4*y.b + z.b : Int) : ℝ) / ((6*unitScale : Int) : ℝ) := by
  simp only [knotsOK, Bool.and_eq_true, decide_eq_true_eq] at hk
  have hok : tableOK d t = true := List.all_eq_true.mp hk.2 t ht
  simp only [tableOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hd : 0 < d := hk.1.1
  have hm : 0 < t.label := hok.1.1.1.2
  have hc := hok.2
  match he : t.rows.drop 14 with
  | [] | [_] | [_,_] =>
      rw [he] at hc
      contradiction
  | x :: y :: z :: rest =>
      rw [he] at hc
      simp only [centerOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      refine ⟨x,y,z,rest,rfl,hc.1.1.1,hc.1.1.2,?_⟩
      exact center_margin (by exact_mod_cast hc.1.2) (by norm_num [unitScale])
        (by exact_mod_cast hm) (by exact_mod_cast hd) (by exact_mod_cast hc.2)

/-! ### The normalized second derivative and strict concavity -/
open Set Filter
open scoped Topology

def correction (k t : ℝ) : ℝ :=
  Real.sqrt t ^ 2 * (1 - Real.sqrt t) / (1 - k * Real.sqrt t)

def correctionSlope (k t : ℝ) : ℝ :=
  (1 - Real.sqrt t) / (1 - k * Real.sqrt t) +
  (k - 1) * Real.sqrt t / (2 * (1 - k * Real.sqrt t)^2)

/-- F_m(√t), with the two profile values fixed. -/
def profile (k h s a b t : ℝ) : ℝ :=
  Real.sqrt t * (1 - Real.sqrt t) + s * (a * correction k t + b * correction h t)

def profileSlope (k h s a b t : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt t) - 1) +
  s * (a * correctionSlope k t + b * correctionSlope h t)

theorem correction_deriv {k t : ℝ} (ht : 0 < t) (hk : 1 - k * Real.sqrt t ≠ 0) :
    HasDerivAt (correction k) (correctionSlope k t) t := by
  have hs := Real.hasDerivAt_sqrt ht.ne'
  have hpos := (Real.sqrt_pos.mpr ht).ne'
  refine (((hs.pow 2).mul (hs.const_sub 1)).div
    ((hs.const_mul k).const_sub 1) hk).congr_deriv ?_
  unfold correctionSlope
  generalize Real.sqrt t = y at hpos hk ⊢
  field_simp [hpos,hk]
  ring

theorem correctionSlope_deriv {k t : ℝ} (ht : 0 < t) (hk : 1 - k * Real.sqrt t ≠ 0) :
    HasDerivAt (correctionSlope k) (-Q k (Real.sqrt t) / (4 * Real.sqrt t ^ 3)) t := by
  have hs := Real.hasDerivAt_sqrt ht.ne'
  have hpos := (Real.sqrt_pos.mpr ht).ne'
  have hd := (hs.const_mul k).const_sub 1
  have h₁ := (hs.const_sub 1).div hd hk
  have h₂ := (hs.const_mul (k-1)).div ((hd.pow 2).const_mul 2)
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 hk))
  refine (h₁.add h₂).congr_deriv ?_
  unfold Q
  generalize Real.sqrt t = y at hpos hk ⊢
  field_simp [hpos,hk]
  ring

theorem profile_deriv {k h t : ℝ} (s a b : ℝ) (ht : 0 < t)
    (hk : 1 - k * Real.sqrt t ≠ 0) (hh : 1 - h * Real.sqrt t ≠ 0) :
    HasDerivAt (profile k h s a b) (profileSlope k h s a b t) t := by
  have hs := Real.hasDerivAt_sqrt ht.ne'
  have hpos := (Real.sqrt_pos.mpr ht).ne'
  have hg : HasDerivAt (fun z => Real.sqrt z * (1 - Real.sqrt z))
      (1 / (2 * Real.sqrt t) - 1) t := by
    refine (hs.mul (hs.const_sub 1)).congr_deriv ?_
    generalize Real.sqrt t = y at hpos ⊢
    field_simp [hpos]
    ring
  exact hg.add ((((correction_deriv ht hk).const_mul a).add
    ((correction_deriv ht hh).const_mul b)).const_mul s)

theorem profileSlope_deriv {k h t : ℝ} (s a b : ℝ) (ht : 0 < t)
    (hk : 1 - k * Real.sqrt t ≠ 0) (hh : 1 - h * Real.sqrt t ≠ 0) :
    HasDerivAt (profileSlope k h s a b)
      (-(1 + s * (a * Q k (Real.sqrt t) + b * Q h (Real.sqrt t))) /
       (4 * Real.sqrt t ^ 3)) t := by
  have hs := Real.hasDerivAt_sqrt ht.ne'
  have hpos := (Real.sqrt_pos.mpr ht).ne'
  have hg : HasDerivAt (fun z => 1 / (2 * Real.sqrt z) - 1)
      (-1 / (4 * Real.sqrt t ^ 3)) t := by
    refine (((hasDerivAt_const t (1:ℝ)).div (hs.const_mul 2)
      (mul_ne_zero two_ne_zero hpos)).sub_const 1).congr_deriv ?_
    generalize Real.sqrt t = y at hpos ⊢
    field_simp [hpos]
    ring
  refine (hg.add ((((correctionSlope_deriv ht hk).const_mul a).add
    ((correctionSlope_deriv ht hh).const_mul b)).const_mul s)).congr_deriv ?_
  ring

theorem profile_strictConcave {k h s a b : ℝ} (hk : k ∈ Ico (0:ℝ) 1)
    (hh : h ∈ Ico (0:ℝ) 1)
    (hq : ∀ y ∈ Icc (0:ℝ) 1, 0 < 1 + s*(a*Q k y + b*Q h y)) :
    StrictConcaveOn ℝ (Icc (0:ℝ) 1) (profile k h s a b) := by
  have hroot {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : Real.sqrt x ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx.2
  have hd {r x : ℝ} (hr : r ∈ Ico (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
      1 - r * Real.sqrt x ≠ 0 := by
    have hr' : r * Real.sqrt x < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hroot hx) hr.1) (by simpa using hr.2)
    exact (sub_pos.mpr hr').ne'
  have hs : ContinuousOn Real.sqrt (Icc (0:ℝ) 1) := Real.continuous_sqrt.continuousOn
  have hc {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) :
      ContinuousOn (correction r) (Icc (0:ℝ) 1) :=
    ((hs.pow 2).mul (continuousOn_const.sub hs)).div
      (continuousOn_const.sub (continuousOn_const.mul hs)) (fun _ hx => hd hr hx)
  have hcont : ContinuousOn (profile k h s a b) (Icc (0:ℝ) 1) :=
    (hs.mul (continuousOn_const.sub hs)).add
      (continuousOn_const.mul ((continuousOn_const.mul (hc hk)).add
          (continuousOn_const.mul (hc hh))))
  refine strictConcaveOn_of_deriv2_neg (convex_Icc _ _) hcont ?_
  rw [interior_Icc]
  intro x hx
  have he : deriv (profile k h s a b) =ᶠ[𝓝 x] profileSlope k h s a b := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    have hz' : z ∈ Icc (0:ℝ) 1 := ⟨hz.1.le,hz.2.le⟩
    exact (profile_deriv s a b hz.1 (hd hk hz') (hd hh hz')).deriv
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.le⟩
  have h₂ := (profileSlope_deriv s a b hx.1 (hd hk hx') (hd hh hx')).congr_of_eventuallyEq he
  change deriv (deriv (profile k h s a b)) x < 0
  rw [h₂.deriv]
  exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (hq (Real.sqrt x) ⟨Real.sqrt_nonneg _,hroot hx'⟩))
    (mul_pos (by norm_num) (pow_pos (Real.sqrt_pos.mpr hx.1) 3))

theorem k_strictConcave {s t : Table} (hst : (s,t) ∈ kTables.zip kTables.tail)
    {ι : Type*} [Fintype ι] (c : ι → Row × Row) (ω : ι → ℝ)
    (hc : ∀ i, c i ∈ s.rows.zip t.rows) (hω : ∀ i, 0 ≤ ω i) (hω' : ∑ i, ω i = 1)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    StrictConcaveOn ℝ (Icc (0:ℝ) 1)
      (profile (30/100) (85/100) (parameter s t 1000 w)
        (weighted c ω Row.a₁ w) (weighted c ω Row.a₂ w)) := by
  refine profile_strictConcave ?_ ?_ ?_
  · norm_num [mem_Ico]
  · norm_num [mem_Ico]
  intro y hy
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 108316/1000000)
    (k_curvature hst c ω hc hω hω' hw hw' hy.1 hy.2)

theorem g_strictConcave {s t : Table} (hst : (s,t) ∈ gTables.zip gTables.tail)
    {ι : Type*} [Fintype ι] (c : ι → Row × Row) (ω : ι → ℝ)
    (hc : ∀ i, c i ∈ s.rows.zip t.rows) (hω : ∀ i, 0 ≤ ω i) (hω' : ∑ i, ω i = 1)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    StrictConcaveOn ℝ (Icc (0:ℝ) 1)
      (profile (50/100) (94/100) (parameter s t 100000 w)
        (weighted c ω Row.a₁ w) (weighted c ω Row.a₂ w)) := by
  refine profile_strictConcave ?_ ?_ ?_
  · norm_num [mem_Ico]
  · norm_num [mem_Ico]
  intro y hy
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 113888/1000000)
    (g_curvature hst c ω hc hω hω' hw hw' hy.1 hy.2)

end NoiseStability.Certificates
