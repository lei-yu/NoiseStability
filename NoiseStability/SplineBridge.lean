import NoiseStability.SplineShape
import NoiseStability.Eligibility

/-!
# Using the Section 11 tables in the dimension induction

`select` supplies adjacent tables at every parameter in the two windows.
Each such choice determines all three mean-dependent profiles. Its
endpoints, center, strict surplus, affine pieces and concavity are proved
here. The remaining hypotheses are collected in `Numerics`.
-/

noncomputable section
namespace NoiseStability.Spline
open Certificates Bridge Set

set_option maxHeartbeats 1000000

def tables (small : Bool) := if small then gTables else kTables
def labels (small : Bool) := if small then gLabels else kLabels
def scale (small : Bool) : ℤ := if small then 100000 else 1000
def pole₁ (small : Bool) : ℤ := if small then 50 else 30
def pole₂ (small : Bool) : ℤ := if small then 94 else 85
def lowerBound (small : Bool) : ℤ := if small then 113888 else 108316

def Window (ρ : ℝ) (small : Bool) : Prop :=
  if small then 1/400 ≤ s ρ ∧ s ρ ≤ 7/100
  else 7/100 ≤ s ρ ∧ s ρ ≤ 13/40

structure Selection (ρ : ℝ) (small : Bool) where
  window : Window ρ small
  A : Table
  B : Table
  w : ℝ
  pair : (A,B) ∈ (tables small).zip (tables small).tail
  lo : 0 ≤ w
  hi : w ≤ 1
  param : s ρ = parameter A B (scale small) w

private theorem crosses (a b : Table) (l : List Table) {z : ℝ}
    (ha : (a.label:ℝ) ≤ z) (hb : z ≤ ((b::l).getLast (by simp)).label) :
    ∃ u v, (u,v) ∈ (a::b::l).zip (b::l) ∧ (u.label:ℝ) ≤ z ∧ z ≤ v.label := by
  induction l generalizing a b with
  | nil => exact ⟨a,b,List.mem_cons_self,ha,hb⟩
  | cons c l ih =>
    rcases le_total z (b.label:ℝ) with h|h
    · exact ⟨a,b,List.mem_cons_self,ha,h⟩
    obtain ⟨u,v,hp,hu,hv⟩ := ih b c h hb
    exact ⟨u,v,List.mem_cons_of_mem _ hp,hu,hv⟩

private theorem weight {a b : Table} {d : ℤ} {r : ℝ} (hd : 0 < d)
    (ha : (a.label:ℝ) ≤ (d:ℝ)*r) (hb : (d:ℝ)*r ≤ b.label) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ r = parameter a b d w := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rcases (ha.trans hb).eq_or_lt with he|he
  · refine ⟨0,le_rfl,zero_le_one,?_⟩
    rw [parameter,eq_div_iff hd'.ne']
    unfold lerp
    linarith only [he,ha,hb]
  have h := sub_pos.mpr he
  refine ⟨((d:ℝ)*r - a.label)/((b.label:ℝ)-a.label),div_nonneg (sub_nonneg.mpr ha) h.le,
    (div_le_one h).mpr (by linarith only [hb]),?_⟩
  rw [parameter,eq_div_iff hd'.ne']
  unfold lerp
  field_simp [h.ne']
  ring

/-- The g-family begins at 15/100000 and is used starting at 1/400. -/
theorem select {ρ : ℝ} {small : Bool} (hw : Window ρ small) :
    Nonempty (Selection ρ small) := by
  have cross : ∃ u v, (u,v) ∈ (tables small).zip (tables small).tail ∧
      (u.label:ℝ) ≤ (scale small:ℝ)*s ρ ∧ (scale small:ℝ)*s ρ ≤ v.label := by
    cases small
    · change 7/100 ≤ s ρ ∧ s ρ ≤ 13/40 at hw
      apply crosses k70 k80 (kTables.drop 2)
      · change ((70:ℤ):ℝ) ≤ ((1000:ℤ):ℝ)*s ρ
        push_cast
        linarith [hw.1]
      · change ((1000:ℤ):ℝ)*s ρ ≤ ((325:ℤ):ℝ)
        push_cast
        linarith [hw.2]
    · change 1/400 ≤ s ρ ∧ s ρ ≤ 7/100 at hw
      apply crosses g15 g500 (gTables.drop 2)
      · change ((15:ℤ):ℝ) ≤ ((100000:ℤ):ℝ)*s ρ
        push_cast
        linarith [hw.1]
      · change ((100000:ℤ):ℝ)*s ρ ≤ ((7000:ℤ):ℝ)
        push_cast
        linarith [hw.2]
  obtain ⟨u,v,hp,hu,hv⟩ := cross
  obtain ⟨w,hl,hh,he⟩ := weight (a := u) (b := v) (d := scale small)
    (by cases small <;> decide) hu hv
  exact ⟨⟨hw,u,v,w,hp,hl,hh,he⟩⟩

/-- Existence over the union of the two windows. -/
theorem select_any {ρ : ℝ} (hl : 1/400 ≤ s ρ) (hu : s ρ ≤ 13/40) :
    ∃ small, Nonempty (Selection ρ small) := by
  rcases le_total (s ρ) (7/100) with h|h
  · exact ⟨true, select (by exact And.intro hl h)⟩
  · exact ⟨false, select (by exact And.intro h hu)⟩

variable {ρ : ℝ} {small : Bool}

namespace Selection
variable (S : Selection ρ small)

def P : Split.Profiles :=
  profiles S.A S.B S.w ((pole₁ small:ℝ)/100) ((pole₂ small:ℝ)/100)

theorem regime : Regime ρ S.P small := by
  have h := S.window
  cases small <;> simp only [Window,Regime,P,profiles,pole₁,pole₂,
    Bool.false_eq_true,↓reduceIte,Int.cast_ofNat,and_true] at h ⊢ <;> exact h

private theorem knot (b : Bool) : knotsOK (tables b) (labels b) (scale b) = true := by
  cases b
  · exact k_knots
  · exact g_knots

private theorem family (b : Bool) :
    familyOK (tables b) (scale b) (pole₁ b) (pole₂ b) (lowerBound b) = true := by
  cases b
  · exact k_coefficients
  · exact g_coefficients

theorem center : S.P.A₁ (1/2) = 0 ∧ S.P.A₂ (1/2) = 0 ∧ 0 < delta ρ S.P := by
  have h := central (knot small) S.pair S.lo S.hi ((pole₁ small:ℝ)/100) ((pole₂ small:ℝ)/100)
  refine ⟨h.1,h.2.1,?_⟩
  rw [delta,S.param]
  exact sub_pos.mpr h.2.2

theorem straight : Straight S.P 0 (1/200) ∧ Straight S.P (199/200) 1 ∧
    S.P.B 0 = 0 ∧ S.P.B 1 = 0 := by
  obtain ⟨hl,hr⟩ := ends (knot small) S.pair S.w ((pole₁ small:ℝ)/100) ((pole₂ small:ℝ)/100)
  let c := control S.A S.B S.w
  refine ⟨⟨0,200*c 2 Row.b,c 0 Row.a₁,c 0 Row.a₂,?_⟩,
    ⟨200*c 28 Row.b,-200*c 28 Row.b,c 30 Row.a₁,c 30 Row.a₂,?_⟩,?_,?_⟩
  · intro m _ hm
    obtain ⟨he,h₁,h₂⟩ := hl m hm
    refine ⟨he.trans ?_,h₁,h₂⟩
    unfold c
    ring
  · intro m hm _
    obtain ⟨he,h₁,h₂⟩ := hr m hm
    refine ⟨he.trans ?_,h₁,h₂⟩
    unfold c
    ring
  · exact (hl 0 (by norm_num)).1.trans (by ring)
  · exact (hr 1 (by norm_num)).1.trans (by ring)

theorem strictConcave (m : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1) :
    StrictConcaveOn ℝ (Icc (0:ℝ) 1) (value ρ S.P m) := by
  have h := strict (family small) (by cases small <;> decide) S.pair S.lo S.hi hm hm'
  rw [← S.param] at h
  exact h

/-- The field expected by `Bridge.Checks.concave`. -/
theorem concave (m a b t : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t) * value ρ S.P m a + t * value ρ S.P m b ≤ value ρ S.P m ((1-t)*a + t*b) := by
  exact (S.strictConcave m hm hm').concaveOn.2 ⟨ha,ha'⟩ ⟨hb,hb'⟩
    (sub_nonneg.mpr ht') ht (by ring)

end Selection

/-- Outstanding comparisons for these particular profiles.  The five
small-window implications are vacuous in the k-family. -/
structure Numerics (S : Selection ρ small) where
  base : BaseSix ρ S.P small
  feasible : ∀ m x : ℝ, 1/400 ≤ m → m ≤ 399/400 → 0 < x → Guard small m x →
    ∃ K Q : ℝ, 0 < K ∧ 2 * s ρ * x * |Q| ≤ 1 - K * x ^ 2 ∧
      Split.WholeSquare (state ρ m x K Q) S.P
  slope : ℝ
  gain : ℝ
  positive : small = true → ∀ m : ℝ,
    (55/100 ≤ m ∧ m ≤ 85/100) ∨ (86/100 ≤ m ∧ m ≤ 91/100) →
      0 ≤ S.P.A₁ m ∧ 0 ≤ S.P.A₂ m
  lines : small = true → ∀ m : ℝ, Lines m (S.P.B m)
  or_line : small = true → ∀ m : ℝ, 11/16 ≤ m → m ≤ 13/16 →
    S.P.B m < 176776/1000000 - s ρ / 16 - slope * (m-3/4) + gain
  radial : small = true → ∀ {n : ℕ} (f : Cube (n+7) → ℝ), Boolean f → Monotone f →
    Shifted f → Lines (avg f) (Y ρ f) → Extra true (avg f) (width f)
  annulus : small = true → ∀ {n : ℕ} (f : Cube (n+7) → ℝ), Boolean f → Monotone f →
    Shifted f → 1/80 ≤ Bridge.dist f (topOR (n+5)) → Bridge.dist f (topOR (n+5)) ≤ 1/16 →
      Y ρ (topOR (n+5)) - slope * (avg f - 3/4) + gain ≤ Y ρ f

namespace Numerics
variable {S : Selection ρ small} (N : Numerics S)

/-- Assemble the inputs of the induction using the verified shape fields. -/
def checks : Checks ρ where
  P := S.P
  small := small
  regime := S.regime
  center₁ := S.center.1
  center₂ := S.center.2.1
  surplus := S.center.2.2
  left := S.straight.1
  right := S.straight.2.1
  concave := S.concave
  base := N.base
  feasible := N.feasible
  slope := N.slope
  gain := N.gain
  positive := N.positive
  lines := N.lines
  or_line := N.or_line
  radial := N.radial
  annulus := N.annulus

include N in
theorem stability (hρ : 0 < ρ) (hρ' : ρ < 1) {n : ℕ} {f : Cube n → ℝ}
    (hf : Boolean f) (hb : Balanced f) :
    benchmark ρ ≤ half ρ f ∧ (half ρ f = benchmark ρ ↔ Dictator f) :=
  Checks.stability hρ hρ' N.checks hf hb

end Numerics
end NoiseStability.Spline
