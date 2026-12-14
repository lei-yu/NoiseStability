import NoiseStability.Main
import NoiseStability.Horizontal
import NoiseStability.ShiftScalar

/-!
# Statements independent of the choice of verification method
The three propositions below express the paper's conclusions. Equivalence
of the first two and sharpness below 1/2 require no numerical hypotheses.
-/
noncomputable section
namespace NoiseStability

def OneSidedHalf : Prop :=
  ∀ {n : ℕ} {f : Cube n → ℝ} {ρ : ℝ}, 0 ≤ ρ → ρ ≤ 1 → Boolean f → Balanced f →
    benchmark ρ ≤ half ρ f ∧
    (0 < ρ → ρ < 1 → (half ρ f = benchmark ρ ↔ Dictator f))

def OneSidedTsallis : Prop :=
  ∀ {n : ℕ} {f : Cube n → ℝ} {ρ α : ℝ}, 0 ≤ ρ → ρ ≤ 1 → Boolean f → Balanced f →
    1/2 ≤ α → α ≤ 2 → TsallisConclusion α ρ f

def QuantitativeBoundary : Prop :=
  ∀ {n : ℕ} {f : Cube n → ℝ} {α : ℝ}, 0 < n → Boolean f → Balanced f → 1/2 ≤ α →
    Boundary.Quantitative α f ∧ (boundary α f = 1/2 ↔ Dictator f)

theorem half_iff_tsallis : OneSidedHalf ↔ OneSidedTsallis := by
  constructor
  · intro H n f ρ α hρ hρ' hf hb ha ha'
    have h := H hρ hρ' hf hb
    exact tsallis_of_half hρ hρ' hf hb (fun hr hr' => ⟨h.1,h.2 hr hr'⟩) ha ha'
  · intro H n f ρ hρ hρ' hf hb
    have ht := H (α := 1/2) hρ hρ' hf hb le_rfl (by norm_num)
    have hd := half_kernel_gap ρ hb
    refine ⟨by linarith only [ht.1, hd], ?_⟩
    intro hp hq
    rw [← ht.2 hp hq]
    constructor <;> intro h <;> linarith only [hd,h]

theorem half_from_ranges (c : Remaining) : OneSidedHalf :=
  fun hρ hρ' hf hb => theorem1 c hρ hρ' hf hb

theorem tsallis_from_ranges (c : Remaining) : OneSidedTsallis :=
  half_iff_tsallis.mp (half_from_ranges c)

theorem boundary_from_half (H : OneSidedHalf) {n : ℕ} {f : Cube n → ℝ} {α : ℝ}
    (hf : Boolean f) (hb : Balanced f) (ha : 1/2 ≤ α) : 1/2 ≤ boundary α f :=
  (boundary_of_half hf hb (fun _ h k => (H h.le k.le hf hb).1)).trans (boundary_mono hf ha)

theorem quantitative_from_estimates (C : Boundary.FarEstimate) (L : Boundary.Horizontal) :
    QuantitativeBoundary := by
  intro n f α hn hf hb ha
  have h := Boundary.quantitative C L hn hf hb ha
  exact ⟨h, Boundary.rigidity h⟩

/-- The small-set estimate used below, specialized to the only
threshold and constant needed in the proof of Corollary 3. -/
def SmallBoundary : Prop :=
  ∀ {n : ℕ} {f : Cube n → ℝ}, Boolean f → 1 - avg f ≤ 1/100 →
    2*(1-avg f) + 2*min (28/100*(1-avg f)) (12/100000) ≤ boundary (1/2) f

theorem shifted_boundary {n : ℕ} {f : Cube n → ℝ} (hf : Boolean f) :
    Boundary.D (avg f) ≤ Shifted.cost f := Shifted.shifted ShiftScalar.scalar hf

theorem corollary3_of_small (C : Boundary.FarEstimate) (hs : SmallBoundary) :
    QuantitativeBoundary :=
  quantitative_from_estimates C (Boundary.horizontal_of_shifted hs ShiftScalar.scalar)

/-- The last assertion of Theorem 1 in terms of ρ, not the flip probability. -/
theorem sharpness_rho {α : ℝ} (ha : 0 < α) (ha' : α < 1/2) :
    ∃ k : ℕ, Boolean (majority k) ∧ Balanced (majority k) ∧
      ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ ρ : ℝ, r < ρ → ρ < 1 →
        score (fun t => t ^ α) ρ (majority k) < target (fun t => t ^ α) ρ := by
  obtain ⟨k,hk,hb,ε,he,h⟩ := sharpness ha ha'
  refine ⟨k,hk,hb,max 0 (1-2*ε),le_max_left _ _,max_lt (by norm_num) (by linarith),?_⟩
  intro ρ hr hr'
  have hu := (max_lt_iff.mp hr).2
  have hv := h ((1-ρ)/2) (by linarith) (by linarith)
  rwa [show 1-2*((1-ρ)/2) = ρ by ring] at hv

end NoiseStability
