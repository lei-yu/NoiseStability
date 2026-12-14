import NoiseStability.Curvature
import NoiseStability.Split

/-!
# Explicit profiles in Section 11

The controls are interpolated before evaluating a cubic. On interior spans
we use the three de Boor stages. The center has the closed formula with
weights (1,4,1)/6. On each outermost span the two endpoint values suffice
since the input controls reproduce an affine function. These special
formulas are part of the definition. No general theorem identifying
different implementations of B-spline evaluation is assumed.

All shape properties below are for real arguments throughout each span.
-/

noncomputable section
namespace NoiseStability.Spline
open Certificates Set

set_option maxHeartbeats 1200000

/-- A simultaneous evaluation of any of the three columns. -/
abbrev Values := (Row → ℤ) → ℝ

def blend (x y : Values) (w : ℝ) : Values := fun a => lerp (x a) (y a) w

def control (s t : Table) (w : ℝ) (i : ℕ) : Values :=
  fun a => entry a (s.rows[i]?.getD default, t.rows[i]?.getD default) w

def interiorKnots : List ℕ :=
  [5,10,20,40,50,100,150,200,250,300,350,400,450,500,550,600,
    650,700,750,800,850,900,950,960,980,990,995]

def knot (i : ℕ) : ℝ :=
  ((([0,0,0,0] ++ interiorKnots ++ [1000,1000,1000,1000])[i]?.getD 1000 : ℕ) : ℝ)/1000

def spanIndex (m : ℝ) : ℕ :=
  min 27 (interiorKnots.takeWhile fun n => decide ((n:ℝ)/1000 ≤ m)).length

/-- Clamping ensures a convex interpolation even for an out-of-range input. -/
def fraction (m : ℝ) (i j : ℕ) : ℝ :=
  max 0 (min 1 ((m-knot i)/(knot j-knot i)))

def deBoor (c : ℕ → Values) (m : ℝ) : Values :=
  let j := spanIndex m
  let a := blend (c j) (c (j+1)) (fraction m (j+1) (j+4))
  let b := blend (c (j+1)) (c (j+2)) (fraction m (j+2) (j+5))
  let d := blend (c (j+2)) (c (j+3)) (fraction m (j+3) (j+6))
  let p := blend a b (fraction m (j+2) (j+4))
  let q := blend b d (fraction m (j+3) (j+5))
  blend p q (fraction m (j+3) (j+4))

def eval (c : ℕ → Values) (m : ℝ) : Values :=
  if m ≤ 1/200 then blend (c 0) (c 2) (200*m)
  else if 199/200 ≤ m then blend (c 30) (c 28) (200*(1-m))
  else if m = 1/2 then blend (blend (c 14) (c 16) (1/2)) (c 15) (2/3)
  else deBoor c m

def profiles (s t : Table) (w k h : ℝ) : Split.Profiles :=
  let f := eval (control s t w)
  ⟨fun m => f m Row.b, fun m => f m Row.a₁, fun m => f m Row.a₂, k,h⟩

/-- Pointwise convexity is all that is needed for the spline evaluation. -/
theorem eval_preserves {c : ℕ → Values} {P : Values → Prop}
    (hc : ∀ i, i < 31 → P (c i))
    (hblend : ∀ {x y : Values} {u : ℝ}, P x → P y → 0 ≤ u → u ≤ 1 → P (blend x y u))
    {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) : P (eval c m) := by
  unfold eval
  split
  · exact hblend (hc _ (by decide)) (hc _ (by decide)) (by linarith) (by linarith)
  split
  · exact hblend (hc _ (by decide)) (hc _ (by decide)) (by linarith) (by linarith)
  split
  · exact hblend (hblend (hc _ (by decide)) (hc _ (by decide)) (by norm_num) (by norm_num))
      (hc _ (by decide)) (by norm_num) (by norm_num)
  have hj : spanIndex m ≤ 27 := min_le_left _ _
  have hf : ∀ {x y : Values} {i j : ℕ}, P x → P y → P (blend x y (fraction m i j)) := by
    intro x y i j hx hy
    exact hblend hx hy (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))
  dsimp only [deBoor]
  repeat' first | apply hf | apply hc | omega

/-- Integer membership of each row is used before taking any real blend. -/
theorem control_mem {s t : Table} (hs : s.rows.length = 31) (ht : t.rows.length = 31)
    (i : ℕ) (hi : i < 31) :
    (s.rows[i]?.getD default, t.rows[i]?.getD default) ∈ s.rows.zip t.rows := by
  have h : i < (s.rows.zip t.rows).length := by rw [List.length_zip,hs,ht]; omega
  have hr := List.getElem_mem h
  rw [List.getElem_zip] at hr
  rw [List.getElem?_eq_getElem (show i < s.rows.length by omega),
      List.getElem?_eq_getElem (show i < t.rows.length by omega)]
  exact hr

theorem strict {d K H bound : Int} {tables : List Table}
    (hf : familyOK tables d K H bound = true) (hb : 0 < bound)
    {s t : Table} (hst : (s,t) ∈ tables.zip tables.tail)
    {w m : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 1) :
    StrictConcaveOn ℝ (Icc (0:ℝ) 1)
      (profile ((K:ℝ)/100) ((H:ℝ)/100) (parameter s t d w)
        ((eval (control s t w) m) Row.a₁) ((eval (control s t w) m) Row.a₂)) := by
  simp only [familyOK,Bool.and_eq_true,decide_eq_true_eq] at hf
  rcases hf with ⟨⟨⟨⟨hd,hK⟩,hKH⟩,hH⟩,hall⟩
  have hs : spanOK (controlOK d K H bound) s t = true := List.all_eq_true.mp hall _ hst
  simp only [spanOK,Bool.and_eq_true,beq_iff_eq] at hs
  have h₁ : (0:ℝ) < K := by exact_mod_cast hK
  have h₂ : (K:ℝ) < H := by exact_mod_cast hKH
  have h₃ : (H:ℝ) < 100 := by exact_mod_cast hH
  apply profile_strictConcave (by constructor <;> linarith) (by constructor <;> linarith)
  intro y hy
  let val (v : Values) := 1 + parameter s t d w *
    (v Row.a₁ * Q ((K:ℝ)/100) y + v Row.a₂ * Q ((H:ℝ)/100) y)
  have hb' : (0:ℝ) < bound := by exact_mod_cast hb
  refine lt_of_lt_of_le (show (0:ℝ) < (bound:ℝ)/1000000 by positivity) ?_
  apply eval_preserves (P := fun v => (bound:ℝ)/1000000 ≤ val v) _ _ hm hm'
  · intro i hi
    have hr := control_mem hs.1.1.2 hs.1.2 i hi
    exact row_sound (s := s) (t := t) (r := (s.rows[i]?.getD default, t.rows[i]?.getD default))
      hd hK hKH hH (List.all_eq_true.mp hs.2 _ hr) hw hw' hy.1 hy.2
  · intro x z u hx hz hu hu'
    have hx' := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu')
    have hz' := mul_le_mul_of_nonneg_left hz hu
    dsimp only [val,blend,lerp] at hx' hz' ⊢
    linarith only [hx',hz']

/-! ## Strict surplus under interpolation -/

theorem center_convex {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : 0 ≤ w) (hw' : w ≤ 1) :
    Split.center (lerp x y w) ≤ lerp (Split.center x) (Split.center y) w := by
  have hw₀ := sub_nonneg.mpr hw'
  let a := Real.sqrt (1+x)
  let b := Real.sqrt (1+y)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ht : lerp a b w ≤ Real.sqrt (1 + lerp x y w) := by
    have hA : a^2 = 1+x := Real.sq_sqrt (by positivity)
    have hB : b^2 = 1+y := Real.sq_sqrt (by positivity)
    rw [Real.le_sqrt (by unfold lerp; positivity) (by unfold lerp; positivity)]
    unfold lerp
    linarith only [hA,congrArg (fun q : ℝ => w*q) hA,
      congrArg (fun q : ℝ => w*q) hB, mul_nonneg (mul_nonneg hw hw₀) (sq_nonneg (a-b))]
  have hs : 0 ≤ lerp a b w := by unfold lerp; positivity
  apply le_trans (show Split.center (lerp x y w) ≤ 1/(2*(1+lerp a b w)) from
    one_div_le_one_div_of_le (by positivity) (by linarith only [ht]))
  change _ ≤ lerp (1/(2*(1+a))) (1/(2*(1+b))) w
  have h₁ : 0 < 1+a := by positivity
  have h₂ : 0 < 1+b := by positivity
  have h₃ : 0 < 1+lerp a b w := by positivity
  change _ ≤ (1-w)*(1/(2*(1+a))) + w*(1/(2*(1+b)))
  field_simp [h₁.ne',h₂.ne',h₃.ne']
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold lerp
  linarith only [mul_nonneg (mul_nonneg hw hw₀) (sq_nonneg (a-b))]

def middle (t : Table) : Values := fun a =>
  ((a (t.rows[14]?.getD default) + 4*a (t.rows[15]?.getD default) +
      a (t.rows[16]?.getD default) : ℤ) : ℝ) / ((6*unitScale : ℤ) : ℝ)

theorem middle_sound {ts : List Table} {labels : List ℤ} {d : ℤ}
    (hk : knotsOK ts labels d = true) {t : Table} (ht : t ∈ ts) :
    middle t Row.a₁ = 0 ∧ middle t Row.a₂ = 0 ∧
      Split.center ((t.label:ℝ)/d) < middle t Row.b ∧ 0 ≤ (t.label:ℝ)/d := by
  obtain ⟨x,y,z,rest,he,h₁,h₂,hm⟩ := knot_center hk ht
  have hx : t.rows[14]? = some x := by
    rw [show 14 = 14+0 from rfl, ← List.getElem?_drop, he]; rfl
  have hy : t.rows[15]? = some y := by
    rw [show 15 = 14+1 from rfl, ← List.getElem?_drop, he]; rfl
  have hz : t.rows[16]? = some z := by
    rw [show 16 = 14+2 from rfl, ← List.getElem?_drop, he]; rfl
  simp only [knotsOK, Bool.and_eq_true, decide_eq_true_eq] at hk
  have hok : tableOK d t = true := List.all_eq_true.mp hk.2 t ht
  simp only [tableOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hD : (0:ℝ) < d := by exact_mod_cast hk.1.1
  have hT : (0:ℝ) < t.label := by exact_mod_cast hok.1.1.1.2
  simp only [middle,hx,hy,hz,Option.getD_some,h₁,h₂,Int.cast_zero,zero_div]
  exact ⟨trivial,trivial,hm,by positivity⟩

theorem middle_interp (s t : Table) (w : ℝ) (a : Row → ℤ) :
    eval (control s t w) (1/2) a = lerp (middle s a) (middle t a) w := by
  unfold eval
  rw [if_neg (by norm_num),if_neg (by norm_num),if_pos rfl]
  unfold blend control entry lerp middle
  push_cast
  ring

theorem central {ts : List Table} {labels : List ℤ} {d : ℤ}
    (hk : knotsOK ts labels d = true) {s t : Table}
    (hst : (s,t) ∈ ts.zip ts.tail) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (k h : ℝ) :
    (profiles s t w k h).A₁ (1/2) = 0 ∧ (profiles s t w k h).A₂ (1/2) = 0 ∧
    Split.center (parameter s t d w) < (profiles s t w k h).B (1/2) := by
  obtain ⟨hs,ht⟩ := List.of_mem_zip hst
  obtain ⟨h₁,h₂,h₃,h₄⟩ := middle_sound hk hs
  obtain ⟨g₁,g₂,g₃,g₄⟩ := middle_sound hk (List.mem_of_mem_tail ht)
  dsimp only [profiles]
  rw [middle_interp,middle_interp,middle_interp,h₁,h₂,g₁,g₂]
  refine ⟨by simp [lerp],by simp [lerp],?_⟩
  rw [show parameter s t d w = lerp ((s.label:ℝ)/d) ((t.label:ℝ)/d) w by
    unfold parameter lerp; ring]
  apply lt_of_le_of_lt (center_convex h₄ g₄ hw hw')
  unfold lerp
  rcases hw'.eq_or_lt with he|he
  · simpa only [he,sub_self,zero_mul,one_mul,zero_add] using g₃
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₃ (sub_pos.mpr he))
      (mul_le_mul_of_nonneg_left g₃.le hw)

/-! ## The affine pieces at the two ends -/

def flat (u v : Row) : Prop := u.b = 0 ∧ u.a₁ = v.a₁ ∧ u.a₂ = v.a₂

theorem end_flat {r : List Row} (he : endOK r = true) :
    flat (r[0]?.getD default) (r[2]?.getD default) := by
  match r with
  | [] | [_] | [_,_] | [_,_,_] => contradiction
  | a :: b :: c :: d :: _ =>
    simp only [endOK,Bool.and_eq_true,beq_iff_eq] at he
    rcases he with ⟨⟨⟨⟨⟨⟨⟨⟨h₀,_⟩,_⟩,_⟩,h₁⟩,_⟩,_⟩,h₂⟩,_⟩
    exact ⟨h₀,h₁.symm,h₂.symm⟩

def flatAt (r : List Row) (i j : ℕ) : Prop :=
  flat (r[i]?.getD default) (r[j]?.getD default)

theorem table_flat {ts : List Table} {labels : List ℤ} {d : ℤ}
    (hk : knotsOK ts labels d = true) {t : Table} (ht : t ∈ ts) :
    flatAt t.rows 0 2 ∧ flatAt t.rows 30 28 := by
  simp only [knotsOK, Bool.and_eq_true] at hk
  have hok : tableOK d t = true := List.all_eq_true.mp hk.2 t ht
  simp only [tableOK, Bool.and_eq_true, beq_iff_eq] at hok
  have hlen := hok.1.1.1.1
  have hr := end_flat hok.1.2
  rw [List.getElem?_reverse (show 0 < t.rows.length by omega),
      List.getElem?_reverse (show 2 < t.rows.length by omega),hlen] at hr
  exact ⟨end_flat hok.1.1.2,hr⟩

theorem affine_value {s t : Table} (w : ℝ) {i j : ℕ}
    (hs : flatAt s.rows i j) (ht : flatAt t.rows i j) (z : ℝ) :
    let c := control s t w
    let q := blend (c i) (c j) z
    q Row.b = z * c j Row.b ∧ q Row.a₁ = c i Row.a₁ ∧ q Row.a₂ = c i Row.a₂ := by
  obtain ⟨hs₀,hs₁,hs₂⟩ := hs
  obtain ⟨ht₀,ht₁,ht₂⟩ := ht
  dsimp only [blend,control,entry,lerp]
  rw [hs₀,ht₀,hs₁,hs₂,ht₁,ht₂,Int.cast_zero]
  constructor
  · ring
  constructor <;> ring

/-- Simultaneous linear or constant formulas on each end interval.
No sign restriction is needed for extrapolated inputs. -/
theorem ends {ts : List Table} {labels : List ℤ} {d : ℤ}
    (hk : knotsOK ts labels d = true) {s t : Table}
    (hst : (s,t) ∈ ts.zip ts.tail) (w k h : ℝ) :
    let P := profiles s t w k h
    let c := control s t w
    (∀ m ≤ (1:ℝ)/200, P.B m = 200*m*c 2 Row.b ∧
      P.A₁ m = c 0 Row.a₁ ∧ P.A₂ m = c 0 Row.a₂) ∧
    (∀ m ≥ (199:ℝ)/200, P.B m = 200*(1-m)*c 28 Row.b ∧
      P.A₁ m = c 30 Row.a₁ ∧ P.A₂ m = c 30 Row.a₂) := by
  obtain ⟨hs,ht⟩ := List.of_mem_zip hst
  obtain ⟨hs₁,hs₂⟩ := table_flat hk hs
  obtain ⟨ht₁,ht₂⟩ := table_flat hk (List.mem_of_mem_tail ht)
  dsimp only [profiles]
  constructor
  · intro m hm
    rw [eval,if_pos hm]
    exact affine_value w hs₁ ht₁ _
  · intro m hm
    rw [eval,if_neg (by linarith),if_pos hm]
    exact affine_value w hs₂ ht₂ _

end NoiseStability.Spline
