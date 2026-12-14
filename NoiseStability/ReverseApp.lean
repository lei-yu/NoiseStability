import NoiseStability.Reverse
import NoiseStability.EndRanges

/-!
# Applying reverse hypercontractivity to a monotone Boolean function

Section 3, equation (16). Noise in the selected bit alone produces a random
variable with values 0, q and 1. The moment computation below uses the
pointwise nesting of the two sections and balance. Permuting the selected
bit to the first position preserves all relevant averages.
-/

noncomputable section

namespace NoiseStability.Reverse

open NoiseStability.Removal NoiseStability.Second

variable {n : ℕ} {ρ : ℝ}

/-- Mixture of the two sections, before noise on the other coordinates. -/
private def mixedInput (q : ℝ) (f : Cube (n+1) → ℝ) (x : Cube n) : ℝ :=
  (1-q) * slice f false x + q * slice f true x

private theorem mixedInput_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1)
    {f : Cube (n+1) → ℝ} (hf : Boolean f) (x : Cube n) : 0 ≤ mixedInput q f x :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr h1) ((boolean_slice hf false).mem x).1)
    (mul_nonneg h0 ((boolean_slice hf true).mem x).1)

private theorem noise_after_mix (f : Cube (n+1) → ℝ) (b : Bool) (x : Cube n) :
    noise ρ (mixedInput (bitWeight ρ b true) f) x = noise ρ f (prepend b x) := by
  unfold noise
  rw [sum_split (fun y => weight ρ (prepend b x) y * f y)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [weight_prepend, weight_prepend]
  cases b <;> simp [mixedInput, slice, bitWeight] <;> ring

private theorem avg_lower {f : Cube (n+1) → ℝ} (hf : Boolean f) (hb : Balanced f) :
    avg (slice f false) = disagreement f (coordinate 0 true) := by
  have e0 (x : Cube n) :
      (if f (prepend false x) = coordinate 0 true (prepend false x) then (0:ℝ) else 1)
        = slice f false x := by
    unfold slice
    rcases hf (prepend false x) with h | h <;> simp [coordinate, h]
  have e1 (x : Cube n) :
      (if f (prepend true x) = coordinate 0 true (prepend true x) then (0:ℝ) else 1)
        = 1 - slice f true x := by
    unfold slice
    rcases hf (prepend true x) with h | h <;> simp [coordinate, h]
  unfold Balanced at hb
  rw [mean_slice] at hb
  unfold disagreement
  rw [avg_split]
  simp only [e0, e1]
  rw [avg_sub, avg_const]
  linarith only [hb]

private theorem mean_mixed_power {β : ℝ} (hβ : 0 < β)
    {f : Cube (n+1) → ℝ} (hf : Boolean f) (hm : Monotone f) (hb : Balanced f) (q : ℝ) :
    avg (fun x => mixedInput q f x ^ β) =
      disagreement f (coordinate 0 true) +
        (1 - 2 * disagreement f (coordinate 0 true)) * q ^ β := by
  have hpt (x : Cube n) :
      mixedInput q f x ^ β =
        slice f false x + q ^ β * (slice f true x - slice f false x) := by
    have hn : slice f false x ≤ slice f true x := by
      apply hm
      intro i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    unfold mixedInput
    rcases boolean_slice hf false x with h0 | h0 <;>
      rcases boolean_slice hf true x with h1 | h1
    · rw [h0,h1]; simp [Real.zero_rpow hβ.ne']
    · rw [h0,h1]; simp
    · rw [h0,h1] at hn
      norm_num at hn
    · rw [h0,h1]
      simp [show 1-q+q = 1 by ring]
  have he := avg_lower hf hb
  unfold Balanced at hb
  rw [mean_slice] at hb
  have ht : avg (slice f true) = 1 - avg (slice f false) := by linarith only [hb]
  simp only [hpt]
  rw [avg_add, avg_mul, avg_sub, ht, he]
  ring

private theorem near_first {f : Cube (n+1) → ℝ}
    (hρ : 0 < ρ) (hr : ρ ≤ 1/2)
    (hc : ∀ {u : Cube n → ℝ}, (∀ x, 0 ≤ u x) →
      (avg (fun x => u x ^ (1-ρ^2/2:ℝ))) ^ (1/(2*(1-ρ^2/2)):ℝ) ≤ half ρ u)
    (hf : Boolean f) (hm : Monotone f) (hb : Balanced f) :
    lowL ρ (disagreement f (coordinate 0 true)) ≤ half ρ f := by
  have hβ : 0 < 1 - ρ^2/2 := by nlinarith
  have hq (b : Bool) : 0 ≤ bitWeight ρ b true ∧ bitWeight ρ b true ≤ 1 := by
    unfold bitWeight
    split <;> constructor <;> linarith
  have hc' (b : Bool) := hc (mixedInput_nonneg (hq b).1 (hq b).2 hf)
  have hs (b : Bool) :
      (disagreement f (coordinate 0 true) +
        (1-2 * disagreement f (coordinate 0 true)) * bitWeight ρ b true ^ (1-ρ^2/2:ℝ))
        ^ (1/(2*(1-ρ^2/2)):ℝ) ≤
        avg (fun x => Real.sqrt (noise ρ f (prepend b x))) := by
    have h := hc' b
    rw [mean_mixed_power hβ hf hm hb] at h
    simpa only [half, score, noise_after_mix] using h
  unfold lowL target half score
  rw [avg_split]
  exact div_le_div_of_nonneg_right (add_le_add (hs false) (hs true)) (by norm_num)

/-- Section 3. This reduction does not need the restriction δ ≤ 9/40. -/
theorem near_of_tensor (hρ : 0 < ρ) (hr : ρ ≤ 1/2)
    (hc : ∀ {j : ℕ} {u : Cube j → ℝ}, (∀ x, 0 ≤ u x) →
      (avg (fun x => u x ^ (1-ρ^2/2:ℝ))) ^ (1/(2*(1-ρ^2/2)):ℝ) ≤ half ρ u)
    {k : ℕ} {g : Cube k → ℝ} (bg : Boolean g) (mg : Monotone g) (dg : Balanced g)
    (i : Fin k) :
    lowL ρ (disagreement g (coordinate i true)) ≤ half ρ g := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ m =>
    have bm : Boolean (fun x => g (move i x)) := fun x => bg _
    have mm : Monotone (fun x => g (move i x)) :=
      fun _ _ h => mg (fun j => h (Equiv.swap 0 i j))
    have dm : Balanced (fun x => g (move i x)) := (avg_move i g).trans dg
    have h := near_first hρ hr (fun {_} hu => hc hu) bm mm dm
    rw [disagreement_move, half_move] at h
    exact h

/-- The reduction of the near-dictator bound to the scalar two-point inequality. -/
theorem near (hρ : 0 < ρ) (hr : ρ ≤ 1/2) (h2 : TwoPoint ρ)
    {k : ℕ} {g : Cube k → ℝ} (bg : Boolean g) (mg : Monotone g) (dg : Balanced g)
    (i : Fin k) :
    lowL ρ (disagreement g (coordinate i true)) ≤ half ρ g :=
  near_of_tensor hρ hr (fun {_ _} hu => tensor hρ hr h2 hu) bg mg dg i

end NoiseStability.Reverse
