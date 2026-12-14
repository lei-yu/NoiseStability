import NoiseStability.Statements
import NoiseStability.RemovalLimit
import NoiseStability.TinyProfile

/-!
# Quantitative boundary stability

Retaining the minimum in the target inequality allows a rational profile
to replace the logarithmic small-set estimate in the manuscript. The
only remaining assumption for Corollary 3 is the positive-noise bound
far from the dictators. It is exactly the final field of Remaining.
-/
noncomputable section
namespace NoiseStability

theorem small_boundary : SmallBoundary := by
  intro n f hf hm
  have h := Removal.boundary_refined hf (B := TinyProfile.B)
    (show (0:ℝ) < 1/800 by norm_num) (fun h k => TinyProfile.profile h k)
  exact (TinyProfile.margin (sub_nonneg.mpr (Removal.mean_unit hf).2) hm).trans h

theorem horizontal_bounds : Boundary.Horizontal :=
  Boundary.horizontal_of_shifted small_boundary ShiftScalar.scalar

/-- At distance at most 1/100 from a signed coordinate the quantitative
inequality and rigidity require no assumption on the far regime. -/
theorem quantitative_near {n : ℕ} {f : Cube n → ℝ} {α : ℝ}
    (hf : Boolean f) (hb : Balanced f) (ha : 1/2 ≤ α) (i : Fin n) (b : Bool)
    (h : Boundary.dist f i b ≤ 1/100) :
    1/2 + min (28/100 * Boundary.dist f i b) (12/100000) ≤ boundary α f ∧
    (boundary α f = 1/2 ↔ Dictator f) := by
  have hx := horizontal_bounds.small hf hb i b h
  have hq : 1/2 + min (28/100 * Boundary.dist f i b) (12/100000) ≤ boundary α f := by
    linarith only [hx, Boundary.bound_small hf i b, boundary_mono hf ha]
  exact ⟨hq, Boundary.rigidity ⟨i,b,hq⟩⟩

theorem corollary3 (C : Boundary.FarEstimate) : QuantitativeBoundary :=
  corollary3_of_small C small_boundary

theorem corollary3_from_ranges (c : Remaining) : QuantitativeBoundary := corollary3 c.high

end NoiseStability
