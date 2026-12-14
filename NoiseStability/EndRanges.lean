import NoiseStability.Profiles
import NoiseStability.Removal
import NoiseStability.Compression

/-!
# The low- and high-correlation reductions
The fields of LowInputs and HighInputs are the outstanding estimates.
All numerical constants in inequalities below are exact rationals.
-/
noncomputable section
namespace NoiseStability
open Removal
variable {n : ℕ} {ρ : ℝ} {f : Cube n → ℝ}

theorem sharp_of_compression (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hf : Boolean f) (hb : Balanced f)
    (h : ∀ g : Cube n → ℝ, Boolean g → Monotone g → Balanced g → SharpHalf ρ g) :
    SharpHalf ρ f := by
  obtain ⟨g,b,d,m,l,k⟩ := compress hρ hρ' hf hb
  have hg := h g b m d
  refine ⟨hg.1.trans l, ?_, fun hd => score_dictator _ _ hd⟩
  intro he
  have hge : half ρ g = benchmark ρ := le_antisymm (l.trans_eq he) hg.1
  exact k (hge.trans he.symm) (hg.2.mp hge)

theorem dist_pos (hd : ¬ Dictator f) (i : Fin n) (b : Bool) :
    0 < disagreement f (coordinate i b) := by
  have hn : ∃ x, f x ≠ coordinate i b x := by
    by_contra! h
    exact hd ⟨i, b, h⟩
  obtain ⟨x,hx⟩ := hn
  unfold disagreement avg
  apply div_pos _ (card_pos n)
  apply Finset.sum_pos'
  · intro y _
    split <;> norm_num
  · exact ⟨x, Finset.mem_univ x, by simp [hx]⟩

def phi (u : ℝ) : ℝ := 2 * (Real.sqrt (1+u) - 1)^2
def psi (r : ℝ) : ℝ := (phi r + phi (-r)) / 2
def centeredCost (ρ : ℝ) (f : Cube n → ℝ) :=
  avg (fun x => phi (2 * noise ρ f x - 1))

theorem phi_eq {t : ℝ} (ht : 0 ≤ t) :
    phi (2*t-1) = 2 + 4*t - 4 * Real.sqrt 2 * Real.sqrt t := by
  rw [phi, show 1+(2*t-1) = 2*t by ring, sub_sq, Real.sq_sqrt (by positivity),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem centered_eq (hρ : 0 < ρ) (hρ' : ρ < 1) (hf : Boolean f) (hb : Balanced f) :
    centeredCost ρ f = 4 - 4 * Real.sqrt 2 * half ρ f := by
  have e (x : Cube n) := phi_eq (noise_mem (ρ := ρ) (by linarith) hρ'.le hf.mem x).1
  unfold centeredCost half score
  unfold Balanced at hb
  simp only [e]
  rw [avg_sub, avg_add, avg_const, avg_mul, avg_mul, avg_noise, hb]
  ring

theorem psi_eq (hρ : 0 < ρ) (hρ' : ρ < 1) :
    psi ρ = 4 - 4 * Real.sqrt 2 * benchmark ρ := by
  have hp := phi_eq (t := (1-ρ)/2) (by linarith)
  have hq := phi_eq (t := (1+ρ)/2) (by linarith)
  rw [show 2*((1-ρ)/2)-1 = -ρ by ring] at hp
  rw [show 2*((1+ρ)/2)-1 = ρ by ring] at hq
  unfold psi benchmark target
  linarith only [hp,hq]

theorem psi_lower (hρ : 0 < ρ) (hρ' : ρ < 1) : ρ^2/2 ≤ psi ρ := by
  let s := Real.sqrt (1-ρ^2)
  let d := Real.sqrt 2 * Real.sqrt (1+s)
  have hs : s^2 = 1-ρ^2 := Real.sq_sqrt (by nlinarith)
  have hd : d^2 = 2 * (1+s) := by
    unfold d
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt (by unfold s; positivity)]
  rw [psi_eq hρ hρ', benchmark_formula (by linarith) hρ'.le]
  change ρ^2/2 ≤ 4 - 4 * Real.sqrt 2 * (Real.sqrt (1+s)/2)
  have hi : ρ^2/2 ≤ 4 - 2*d := by
    linarith only [hs, hd, sq_nonneg (s-1), sq_nonneg (d-2)]
  unfold d at hi
  linarith only [hi]

def lowL (ρ δ : ℝ) : ℝ :=
  let β := 1-ρ^2/2
  target (fun q => (δ+(1-2*δ)*q^β)^(1/(2*β))) ρ

def lowBound (ρ : ℝ) : ℝ :=
  3/8 * ρ^2 * (7525/10000 + 2475/10000*ρ^2) +
    ((2:ℝ)^(20*ρ^2/(1-5*ρ^2))-1)/80

private lemma log_bound : Real.log 2 < 7/10 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  calc
    (2:ℝ) < (7/640 + 1)^64 := by norm_num
    _ ≤ Real.exp (7/640)^64 :=
      pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _
    _ = Real.exp (7/10) := by rw [← Real.exp_nat_mul]; norm_num

theorem lowBound_strict (hρ : 0 < ρ) (hr : ρ ≤ 1/10) : lowBound ρ < ρ^2/2 := by
  let t := ρ^2
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/100 := by unfold t; nlinarith
  have hden : 0 < 1-5*t := by linarith
  let y := 14*t/(1-5*t)
  have he : (2:ℝ)^(20*t/(1-5*t)) ≤ Real.exp y := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), Real.exp_le_exp]
    unfold y
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [mul_lt_mul_of_pos_right log_bound ht]) hden.le
  have hi : (1-y) * Real.exp y ≤ 1 := by
    have h := Real.add_one_le_exp (-y)
    rw [Real.exp_neg] at h
    rw [show 1-y = -y+1 by ring]
    exact (mul_le_mul_of_nonneg_right h (Real.exp_pos y).le).trans_eq
      (inv_mul_cancel₀ (Real.exp_pos y).ne')
  have hx : (1-19*t) * Real.exp y ≤ 1-5*t := by
    have hye : (1-5*t)*(1-y) = 1-19*t := by
      unfold y
      field_simp
      ring
    rw [← hye, mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hi hden.le
  have ha : 81/100 * (Real.exp y - 1) ≤ 14*t := by
    by_cases hz : Real.exp y ≤ 1
    · linarith
    linarith only [hx, mul_nonneg (show 0 ≤ 1-19*t-81/100 by linarith)
      (show 0 ≤ Real.exp y - 1 by linarith)]
  unfold lowBound
  change 3/8*t*(7525/10000+2475/10000*t) + ((2:ℝ)^(20*t/(1-5*t))-1)/80 < t/2
  linarith only [ha, he, ht, mul_le_mul_of_nonneg_left ht' ht.le]

def Far (f : Cube n → ℝ) (δ : ℝ) : Prop :=
  ∀ i : Fin n, δ ≤ disagreement f (coordinate i true)

structure LowInputs (ρ : ℝ) : Prop where
  reverse : ∀ {k : ℕ} {g : Cube k → ℝ}, Boolean g → Monotone g → Balanced g →
    ∀ i : Fin k, disagreement g (coordinate i true) ≤ 9/40 →
      lowL ρ (disagreement g (coordinate i true)) ≤ half ρ g
  near : ∀ δ, 0 < δ → δ ≤ 9/40 → benchmark ρ < lowL ρ δ
  tiny : ρ ≤ 1/10 → ∀ {k : ℕ} {g : Cube k → ℝ}, Boolean g → Monotone g →
    Balanced g → Far g (9/40) → centeredCost ρ g ≤ lowBound ρ
  tables : 1/10 ≤ ρ → ∀ {k : ℕ} {g : Cube k → ℝ}, Boolean g → Monotone g →
    Balanced g → Far g (9/40) → centeredCost ρ g ≤ psi ρ - 1/100000

theorem low_sharp (hρ : 0 < ρ) (hρ' : ρ < 1) (C : LowInputs ρ)
    (hf : Boolean f) (hb : Balanced f) : SharpHalf ρ f := by
  apply sharp_of_compression hρ hρ' hf hb
  intro g bg mg dg
  by_cases hd : Dictator g
  · have he : half ρ g = benchmark ρ := score_dictator _ _ hd
    exact ⟨he.ge, fun _ => hd, fun _ => he⟩
  suffices h : benchmark ρ < half ρ g from
    ⟨h.le, fun he => (h.ne he.symm).elim, fun h' => (hd h').elim⟩
  by_cases h : Far g (9/40)
  · have hstrict : centeredCost ρ g < psi ρ := by
      rcases le_total ρ (1/10) with hr | hr
      · exact lt_of_le_of_lt (C.tiny hr bg mg dg h)
          ((lowBound_strict hρ hr).trans_le (psi_lower hρ hρ'))
      · linarith only [C.tables hr bg mg dg h]
    rw [centered_eq hρ hρ' bg dg, psi_eq hρ hρ'] at hstrict
    exact lt_of_mul_lt_mul_left ((sub_lt_sub_iff_left _).mp hstrict) (by positivity)
  · unfold Far at h
    push_neg at h
    obtain ⟨i,hi⟩ := h
    exact (C.near _ (dist_pos hd i true) hi.le).trans_le (C.reverse bg mg dg i hi.le)

def highBound (s : ℝ) := 1/2 + (25006/100000)*s/(1+(12/100)*s)

theorem highBound_strict {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/400) :
    Real.sqrt (1+s) / 2 < highBound s := by
  have hd : 0 < 1+(12/100)*s := by positivity
  have h : (Real.sqrt (1+s) * (1+12/100*s))^2 <
      (1+12/100*s+2*(25006/100000)*s)^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [hs, sq_nonneg s, mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hs')]
  have ht := lt_of_pow_lt_pow_left₀ 2 (by positivity) h
  unfold highBound
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ hd]
  linarith only [ht]

def HighInputs (ρ : ℝ) : Prop :=
  ∀ {k : ℕ} {g : Cube k → ℝ}, Boolean g → Monotone g → Balanced g → Far g (1/125) →
    highBound (Real.sqrt (1 - ρ^2)) ≤ half ρ g

theorem high_sharp (hρ : 0 < ρ) (hρ' : ρ < 1) (hs : Real.sqrt (1 - ρ^2) ≤ 1/400)
    (C : HighInputs ρ) (hf : Boolean f) (hb : Balanced f) : SharpHalf ρ f := by
  apply sharp_of_compression hρ hρ' hf hb
  intro g bg mg dg
  by_cases hd : Dictator g
  · have he : half ρ g = benchmark ρ := score_dictator _ _ hd
    exact ⟨he.ge, fun _ => hd, fun _ => he⟩
  suffices h : benchmark ρ < half ρ g from
    ⟨h.le, fun he => (h.ne he.symm).elim, fun h' => (hd h').elim⟩
  by_cases h : Far g (1/125)
  · rw [benchmark_formula (by linarith) hρ'.le]
    have hn : 0 < Real.sqrt (1-ρ^2) := Real.sqrt_pos.2 (by nlinarith)
    exact (highBound_strict hn hs).trans_le (C bg mg dg h)
  · unfold Far at h
    push_neg at h
    obtain ⟨i,hi⟩ := h
    exact near_dictator_small hρ.le hρ' hs bg dg i true (dist_pos hd _ _) (by linarith)

end NoiseStability
