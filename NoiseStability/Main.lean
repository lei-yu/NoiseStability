import NoiseStability.SplineBridge
import NoiseStability.Low
import NoiseStability.Range
import NoiseStability.Sharpness

/-!
# Assembly of Theorems 1 and 2

`Remaining` lists the outstanding inputs, by correlation range. There is
deliberately no instance or global assumption asserting `Remaining`.
In particular, `theorem1` and `theorem2` are conditional theorems.

See `sharpness`, `tsallis_small`, `sharp_of_band`, and
`Removal.near_dictator_small` for conclusions with no such input.
-/
noncomputable section
namespace NoiseStability

structure Remaining : Prop where
  low : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/2 → LowChecks ρ
  middle : ∀ ρ : ℝ, 1/2 ≤ ρ → ρ ≤ 183/200 → Nonempty (Profiles.Middle ρ)
  cubic : ∀ ρ : ℝ, 183/200 ≤ ρ → ρ ≤ Real.sqrt (1-(129/400:ℝ)^2) →
    Nonempty (Profiles.Cubic ρ)
  bridge : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → 1/400 ≤ Real.sqrt (1-ρ^2) →
    Real.sqrt (1-ρ^2) ≤ 13/40 →
      ∃ small : Bool, ∃ S : Spline.Selection ρ small, Nonempty (Spline.Numerics S)
  high : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → Real.sqrt (1-ρ^2) ≤ 1/400 → HighInputs ρ

variable {n : ℕ} {ρ α : ℝ} {f : Cube n → ℝ}

theorem interior (c : Remaining) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hf : Boolean f) (hb : Balanced f) : SharpHalf ρ f := by
  rcases le_total ρ (1/2) with h | h
  · exact low_sharp hρ hρ' ((c.low ρ hρ h).sound hρ h) hf hb
  rcases le_total ρ (183/200) with h' | h'
  · obtain ⟨C⟩ := c.middle ρ h h'
    exact sharp_of_compression hρ hρ' hf hb (fun _ b m d => Profiles.mid C b m d)
  rcases le_total (Real.sqrt (1-ρ^2)) (13/40) with hs | hs
  · rcases le_total (Real.sqrt (1-ρ^2)) (1/400) with hu | hu
    · exact high_sharp hρ hρ' hu (c.high ρ hρ hρ' hu) hf hb
    · obtain ⟨_,_,⟨C⟩⟩ := c.bridge ρ hρ hρ' hu hs
      exact Spline.Numerics.stability C hρ hρ' hf hb
  · have hc : ρ ≤ Real.sqrt (1-(129/400:ℝ)^2) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by norm_num)]
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 13/40) hs 2
      rw [Real.sq_sqrt (by nlinarith)] at hh
      linarith only [hh]
    obtain ⟨C⟩ := c.cubic ρ h' hc
    exact sharp_of_compression hρ hρ' hf hb
      (fun _ b m d => Profiles.cubic_sharp C b m d)

theorem theorem1 (c : Remaining) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hf : Boolean f) (hb : Balanced f) :
    benchmark ρ ≤ half ρ f ∧
    (0 < ρ → ρ < 1 → (half ρ f = benchmark ρ ↔ Dictator f)) := by
  refine ⟨?_, fun h k => (interior c h k hf hb).2⟩
  rcases hρ.eq_or_lt with h | h
  · subst ρ
    exact (score_zero Real.sqrt hb).ge
  rcases hρ'.eq_or_lt with k | k
  · subst ρ
    exact (score_one Real.sqrt hf hb).ge
  exact (interior c h k hf hb).1

theorem theorem1_signed (c : Remaining) (hρ : -1 ≤ ρ) (hρ' : ρ ≤ 1)
    (hf : Boolean f) (hb : Balanced f) :
    Real.sqrt (1 + Real.sqrt (1 - ρ^2)) / 2 ≤ half ρ f ∧
    (0 < |ρ| → |ρ| < 1 → (half ρ f = benchmark ρ ↔ Dictator f)) := by
  have h := theorem1 c (abs_nonneg ρ) (abs_le.mpr ⟨hρ,hρ'⟩) hf hb
  rw [← benchmark_formula hρ hρ']
  have he : half |ρ| f = half ρ f ∧ benchmark |ρ| = benchmark ρ := by
    rcases le_total 0 ρ with h0 | h0
    · rw [abs_of_nonneg h0]
      exact ⟨rfl,rfl⟩
    · rw [abs_of_nonpos h0]
      exact ⟨score_neg _ _ _, target_neg _ _⟩
  rw [he.1, he.2] at h
  exact h

theorem theorem2 (c : Remaining) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hf : Boolean f) (hb : Balanced f) (ha : 1/2 ≤ α) (ha' : α ≤ 2) :
    TsallisConclusion α ρ f :=
  tsallis_of_half hρ hρ' hf hb (fun h k => interior c h k hf hb) ha ha'

theorem shannon (c : Remaining) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hf : Boolean f) (hb : Balanced f) :
    avg (fun x => noise ρ f x * Real.log (noise ρ f x)) ≤
      (((1-ρ)/2)*Real.log ((1-ρ)/2) + ((1+ρ)/2)*Real.log ((1+ρ)/2))/2 :=
  shannon_of_half hρ hρ' hf hb (fun h k => interior c h k hf hb)

theorem powers_below_one (c : Remaining) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hf : Boolean f) (hb : Balanced f) (ha : 1/2 ≤ α) (ha' : α < 1) :
    target (fun t => t^α) ρ ≤ score (fun t => t^α) ρ f := by
  apply sub_nonpos.mp
  rw [power_gap ha'.ne hb]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha'.le)
    (sub_nonneg.mpr (theorem2 c hρ hρ' hf hb ha (by linarith)).1)

theorem powers_above_one (c : Remaining) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hf : Boolean f) (hb : Balanced f) (ha : 1 < α) (ha' : α ≤ 2) :
    score (fun t => t^α) ρ f ≤ target (fun t => t^α) ρ := by
  apply sub_nonneg.mp
  rw [power_gap ha.ne' hb]
  exact mul_nonneg (sub_nonneg.mpr ha.le)
    (sub_nonneg.mpr (theorem2 c hρ hρ' hf hb (by linarith) ha').1)

theorem symmetric (c : Remaining) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hf : Boolean f) (hb : Balanced f) :
    Real.sqrt ((1-ρ)/2) + Real.sqrt ((1+ρ)/2) ≤
    avg (fun x => Real.sqrt (noise ρ f x) + Real.sqrt (1 - noise ρ f x)) := by
  have hb' : Balanced (fun x => 1 - f x) := by
    unfold Balanced at *
    rw [avg_sub, avg_const, hb]
    norm_num
  have hf' : Boolean (fun x => 1 - f x) := by
    intro x
    rcases hf x with h|h <;> simp [h]
  exact symmetric_of_half ρ (theorem1 c hρ hρ' hf hb).1 (theorem1 c hρ hρ' hf' hb').1

end NoiseStability
