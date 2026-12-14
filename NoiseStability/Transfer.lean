import NoiseStability.Dictators
import NoiseStability.Second
import NoiseStability.Interpolation

/-!
# Transferring one half-order inequality to every order in [1/2,2]

The only comparison assumed here is for the same function and the same
correlation, at order 1/2. The two-point interpolation and second-moment
inputs are proved separately. In the open interval of orders, strictness
uses only the second moment.
-/
noncomputable section
namespace NoiseStability
variable {n : ℕ} {α ρ : ℝ} {f : Cube n → ℝ}

def TsallisConclusion (α ρ : ℝ) (f : Cube n → ℝ) : Prop :=
  score (tsallis α) ρ f ≤ target (tsallis α) ρ ∧
    (0 < ρ → ρ < 1 → (score (tsallis α) ρ f = target (tsallis α) ρ ↔ Dictator f))

lemma half_kernel (t : ℝ) : tsallis (1/2) t = 2*t - 2*Real.sqrt t := by
  rw [tsallis, if_neg (by norm_num : (1:ℝ)/2 ≠ 1), ← Real.sqrt_eq_rpow]
  ring

lemma square_kernel (t : ℝ) : tsallis 2 t = t^2 - t := by
  rw [tsallis, if_neg (by norm_num : (2:ℝ) ≠ 1)]
  norm_num

lemma log_kernel (t : ℝ) : tsallis 1 t = t * Real.log t := by simp [tsallis]

lemma half_kernel_gap (ρ : ℝ) (hb : Balanced f) :
    target (tsallis (1/2)) ρ - score (tsallis (1/2)) ρ f =
      2 * (half ρ f - benchmark ρ) := by
  unfold Balanced at hb
  unfold half benchmark score target
  simp only [half_kernel]
  rw [avg_sub, avg_mul, avg_mul, avg_noise, hb]
  ring

lemma square_kernel_gap (ρ : ℝ) (hb : Balanced f) :
    target (tsallis 2) ρ - score (tsallis 2) ρ f =
      (((1-ρ)/2)^2+((1+ρ)/2)^2)/2 - avg (fun x => (noise ρ f x)^2) := by
  unfold Balanced at hb
  unfold score target
  simp only [square_kernel]
  rw [avg_sub, avg_noise, hb]
  ring

/-- An explicit lower bound on the Tsallis deficit, including order one. -/
theorem transfer_gap (hρ : 0 < ρ) (hρ' : ρ < 1) (hf : Boolean f) (hb : Balanced f)
    (hα : 1/2 < α) (hα' : α < 2) :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧
      B * (half ρ f - benchmark ρ) +
      D * ((((1-ρ)/2)^2+((1+ρ)/2)^2)/2 - avg (fun x => (noise ρ f x)^2))
        ≤ target (tsallis α) ρ - score (tsallis α) ρ f := by
  obtain ⟨A,B,C,D,hB,hD,hP,ep,eq⟩ :=
    two_contact (p := (1-ρ)/2) (q := (1+ρ)/2) hα hα' (by linarith) (by linarith)
  refine ⟨B, D, hB, hD, ?_⟩
  have bound : score (tsallis α) ρ f ≤
      avg (fun x => A - B * Real.sqrt (noise ρ f x) + C * noise ρ f x + D * (noise ρ f x)^2) := by
    apply avg_mono
    intro x
    have h := noise_mem (ρ := ρ) (by linarith) hρ'.le hf.mem x
    exact hP _ h.1 h.2
  unfold Balanced at hb
  rw [avg_add, avg_add, avg_sub, avg_const, avg_mul, avg_mul, avg_mul, avg_noise, hb] at bound
  unfold half benchmark target
  rw [ep, eq]
  unfold score at *
  linarith only [bound]

theorem tsallis_strict (hρ : 0 < ρ) (hρ' : ρ < 1) (hf : Boolean f) (hb : Balanced f)
    (h : SharpHalf ρ f) (hα : 1/2 ≤ α) (hα' : α ≤ 2) (hd : ¬ Dictator f) :
    score (tsallis α) ρ f < target (tsallis α) ρ := by
  have hs := second_moment_strict hρ hρ' hf hb hd
  rcases hα.eq_or_lt with he | ha
  · rw [← he]
    have he' := lt_of_le_of_ne h.1 (fun hz => hd (h.2.mp hz.symm))
    linarith only [half_kernel_gap ρ hb, he']
  rcases hα'.eq_or_lt with he | ha'
  · rw [he]
    linarith only [square_kernel_gap ρ hb, hs]
  obtain ⟨B,D,hB,hD,hgap⟩ := transfer_gap hρ hρ' hf hb ha ha'
  exact sub_pos.mp (lt_of_lt_of_le
    (add_pos_of_nonneg_of_pos (mul_nonneg hB.le (sub_nonneg.mpr h.1))
      (mul_pos hD (sub_pos.mpr hs))) hgap)

/-- Theorem 2 for a given balanced function. At the endpoints the half-order
input is unnecessary. -/
theorem tsallis_of_half (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hf : Boolean f) (hb : Balanced f)
    (h : 0 < ρ → ρ < 1 → SharpHalf ρ f) (hα : 1/2 ≤ α) (hα' : α ≤ 2) :
    TsallisConclusion α ρ f := by
  rcases hρ.eq_or_lt with he | hr
  · subst ρ
    exact ⟨(score_zero _ hb).le, fun h0 => (lt_irrefl _ h0).elim⟩
  rcases hρ'.eq_or_lt with he | hr'
  · subst ρ
    exact ⟨(score_one _ hf hb).le, fun _ h1 => (lt_irrefl _ h1).elim⟩
  by_cases hd : Dictator f
  · have he := score_dictator (tsallis α) ρ hd
    exact ⟨he.le, fun _ _ => ⟨fun _ => hd, fun _ => he⟩⟩
  · have hl := tsallis_strict hr hr' hf hb (h hr hr') hα hα' hd
    exact ⟨hl.le, fun _ _ => ⟨fun he => (hl.ne he).elim, fun hd' => (hd hd').elim⟩⟩

theorem shannon_of_half (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hf : Boolean f) (hb : Balanced f)
    (h : 0 < ρ → ρ < 1 → SharpHalf ρ f) :
    avg (fun x => noise ρ f x * Real.log (noise ρ f x)) ≤
      (((1-ρ)/2)*Real.log ((1-ρ)/2) + ((1+ρ)/2)*Real.log ((1+ρ)/2))/2 := by
  simpa only [score, target, log_kernel] using
    (tsallis_of_half (α := 1) hρ hρ' hf hb h (by norm_num) (by norm_num)).1

/-- Power comparison with its sign left explicit in the factor α−1. -/
theorem power_gap (hα : α ≠ 1) (hb : Balanced f) (ρ : ℝ) :
    target (fun t => t^α) ρ - score (fun t => t^α) ρ f =
      (α-1) * (target (tsallis α) ρ - score (tsallis α) ρ f) := by
  unfold Balanced at hb
  have hne : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  have ht (t : ℝ) : (α-1) * tsallis α t = t^α - t := by
    rw [tsallis, if_neg hα, mul_div_cancel₀ _ hne]
  have hs : (α-1) * score (tsallis α) ρ f = score (fun t => t^α) ρ f - 1/2 := by
    unfold score
    rw [← avg_mul]
    simp only [ht]
    rw [avg_sub, avg_noise, hb]
  rw [mul_sub, hs]
  unfold target
  have hp := ht ((1-ρ)/2)
  have hq := ht ((1+ρ)/2)
  linarith only [hp, hq]

theorem symmetric_of_half (ρ : ℝ)
    (h : benchmark ρ ≤ half ρ f) (h' : benchmark ρ ≤ half ρ (fun x => 1 - f x)) :
    Real.sqrt ((1-ρ)/2) + Real.sqrt ((1+ρ)/2) ≤
    avg (fun x => Real.sqrt (noise ρ f x) + Real.sqrt (1 - noise ρ f x)) := by
  unfold benchmark target half score at h h'
  simp only [noise_compl] at h'
  rw [avg_add]
  linarith only [h, h']

end NoiseStability
