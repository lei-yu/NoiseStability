import NoiseStability.ReverseApp
import NoiseStability.ReverseScalar
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# The near-dictator argument at low correlation
The analytic input is a single scalar inequality at δ = 9/40, for
each ρ. The reverse hypercontractive estimate, its application to
nested sections, and the reduction by concavity are internal proofs.
-/

noncomputable section
namespace NoiseStability
open Removal

theorem reverse_half {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1/2)
    {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (avg (fun x => f x ^ (1-ρ^2/2:ℝ)))^(1/(2*(1-ρ^2/2)):ℝ) ≤ half ρ f :=
  Reverse.tensor hρ hr (fun ha hb => Reverse.two_point hρ hr ha hb) hf

theorem lowL_bound {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1/2)
    {n : ℕ} {f : Cube n → ℝ} (hf : Boolean f) (hm : Monotone f) (hb : Balanced f)
    (i : Fin n) : lowL ρ (disagreement f (coordinate i true)) ≤ half ρ f :=
  Reverse.near hρ hr (fun ha hb' => Reverse.two_point hρ hr ha hb') hf hm hb i

private theorem scalar_concavity {β q w : ℝ} (hb : 1/2 ≤ β)
    (hq : 0 ≤ q) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    (1-w) * Real.sqrt q + w*(9/40+(1-2*(9/40))*q^β)^(1/(2*β)) ≤
      (w*(9/40)+(1-2*(w*(9/40)))*q^β)^(1/(2*β)) := by
  have hb' : 0 < β := by linarith
  have h1 : 1/(2*β) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have he : (q^β)^(1/(2*β)) = Real.sqrt q := by
    rw [← Real.rpow_mul hq, show β*(1/(2*β)) = 1/2 by field_simp; ring, Real.sqrt_eq_rpow]
  have h2 : 0 ≤ 9/40+(1-2*(9/40))*q^β := by
    exact add_nonneg (by norm_num) (mul_nonneg (by norm_num) (by positivity))
  have h := (Real.concaveOn_rpow (by positivity) h1).2
    (Set.mem_Ici.mpr (Real.rpow_nonneg hq β)) (Set.mem_Ici.mpr h2)
    (sub_nonneg.mpr hw') hw (by ring)
  simp only [smul_eq_mul, he] at h
  rw [show (1-w)*q^β+w*(9/40+(1-2*(9/40))*q^β) =
    w*(9/40)+(1-2*(w*(9/40)))*q^β by ring] at h
  exact h

theorem lowL_strict {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1/2)
    (he : benchmark ρ < lowL ρ (9/40)) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 9/40) :
    benchmark ρ < lowL ρ δ := by
  let w := 40*δ/9
  have hw : 0 < w := by unfold w; positivity
  have hw' : w ≤ 1 := by unfold w; linarith
  have hb : 1/2 ≤ 1-ρ^2/2 := by nlinarith
  have hl := scalar_concavity hb (q := (1-ρ)/2) (by linarith) hw.le hw'
  have hu := scalar_concavity hb (q := (1+ρ)/2) (by linarith) hw.le hw'
  have hf : w*(9/40) = δ := by unfold w; ring
  rw [hf] at hl hu
  have hh := mul_lt_mul_of_pos_left he hw
  unfold lowL benchmark target at hh ⊢
  linarith only [hl,hu,hh]

structure LowChecks (ρ : ℝ) : Prop where
  endpoint : benchmark ρ < lowL ρ (9/40)
  tiny : ρ ≤ 1/10 → ∀ {k : ℕ} {g : Cube k → ℝ}, Boolean g → Monotone g →
    Balanced g → Far g (9/40) → centeredCost ρ g ≤ lowBound ρ
  tables : 1/10 ≤ ρ → ∀ {k : ℕ} {g : Cube k → ℝ}, Boolean g → Monotone g →
    Balanced g → Far g (9/40) → centeredCost ρ g ≤ psi ρ - 1/100000

theorem LowChecks.sound {ρ : ℝ} (C : LowChecks ρ) (hρ : 0 < ρ) (hr : ρ ≤ 1/2) :
    LowInputs ρ where
  reverse := fun b m d i _ => lowL_bound hρ hr b m d i
  near := fun _ h k => lowL_strict hρ hr C.endpoint h k
  tiny := C.tiny
  tables := C.tables

end NoiseStability
