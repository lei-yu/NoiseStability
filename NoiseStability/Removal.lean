import NoiseStability.Pair
import NoiseStability.Second
import NoiseStability.Dictators

/-!
# The removal-cost induction, Section 6.2

This file proves Lemma 4 for every profile satisfying the displayed scalar
hypotheses and the two zero endpoint identities. No numerical profile is
assumed to satisfy them. The induction includes inactive bits. In dimension
at least two, it suffices to consider the first bit and the second bit.
-/

noncomputable section

namespace NoiseStability.Removal

open NoiseStability.Pair
open NoiseStability.Second

variable {n : ℕ}

/-- The scalar hypotheses of Lemma 4. -/
structure Refined (σ : ℝ) (B : ℝ → ℝ) : Prop where
  zero : B 0 = 0
  one : B 1 = 0
  center : B (1 / 2) ≤ 45 / 100
  lower : ∀ t, 0 ≤ t → t ≤ 1 → t * (1 - t) ≤ B t
  comparison : ∀ m x : ℝ, 0 ≤ x → x ≤ m → x ≤ 1 - m →
    B m ^ 2 + σ * (B m - (B (m + x) + B (m - x)) / 2) ^ 2 ≤
      ((B (m + x) + B (m - x)) / 2) ^ 2 +
      (x - σ * (B (m + x) - B (m - x))) ^ 2

/-- The expectation of the removal cost H/2, in units of σ. -/
def Y (p : ℝ) (f : Cube n → ℝ) : ℝ :=
  avg (fun x => H (noise (1 - 2 * p) f x)) / (2 * sigma p)

def slice (f : Cube (n + 1) → ℝ) (b : Bool) : Cube n → ℝ :=
  fun x => f (prepend b x)

theorem boolean_slice {f : Cube (n + 1) → ℝ} (hf : Boolean f) (b : Bool) :
    Boolean (slice f b) := fun x => hf (prepend b x)

theorem mean_unit {f : Cube n → ℝ} (hf : Boolean f) :
    0 ≤ avg f ∧ avg f ≤ 1 := by
  have hlo := avg_mono (f := fun _ => 0) (g := f) (fun x => (hf.mem x).1)
  have hhi := avg_mono (f := f) (g := fun _ => 1) (fun x => (hf.mem x).2)
  rw [avg_const] at hlo hhi
  exact ⟨hlo, hhi⟩

theorem mean_slice (f : Cube (n + 1) → ℝ) :
    avg f = (avg (slice f false) + avg (slice f true)) / 2 :=
  avg_split f

theorem noise_slice (f : Cube (n + 1) → ℝ) (p : ℝ) (b : Bool) (x : Cube n) :
    noise (1 - 2 * p) f (prepend b x) =
      (1 - p) * noise (1 - 2 * p) (slice f b) x +
      p * noise (1 - 2 * p) (slice f (!b)) x := by
  unfold noise
  rw [sum_split]
  simp only [weight_prepend, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases b <;> simp [bitWeight, slice] <;> ring

private lemma mean_half (f g : Cube n → ℝ) :
    avg (fun x => (f x + g x) / 2) = (avg f + avg g) / 2 := by
  have he : (fun x => (f x + g x) / 2) = fun x => (1 / 2 : ℝ) * (f x + g x) := by
    funext x
    ring
  rw [he, avg_mul, avg_add]
  ring

private lemma mean_weighted (f : Cube n → ℝ) :
    avg f = ∑ x, (1 / (Fintype.card (Cube n) : ℝ)) * f x := by
  unfold avg
  rw [← Finset.mul_sum]
  ring

/-- A fixed fraction of the mean in either orientation. -/
theorem avg_H {p : ℝ} (hσ : 0 < sigma p) (f : Cube n → ℝ) :
    avg (fun x => H (noise (1 - 2 * p) f x)) = 2 * sigma p * Y p f := by
  unfold Y
  rw [mul_comm (2 * sigma p), div_mul_cancel₀ _ (show 2 * sigma p ≠ 0 by positivity)]

private lemma avg_W {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hσ : 0 < sigma p) {f : Cube n → ℝ} (hf : Boolean f) :
    avg (fun x => W (noise (1 - 2 * p) f x)) = avg f - 2 * sigma p * Y p f := by
  have h (x : Cube n) :
      W (noise (1 - 2 * p) f x) =
      noise (1 - 2 * p) f x - H (noise (1 - 2 * p) f x) :=
    W_eq (noise_mem (by linarith only [hp']) (by linarith only [hp]) hf.mem x).2
  simp only [h]
  rw [avg_sub, avg_noise, avg_H hσ]

private lemma pair_avg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (u v : Cube n → ℝ)
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) :
    0 ≤ avg (fun x => D p (u x) (v x)) ∧
    sigma p ^ 2 * avg (fun x => W (v x) - W (u x)) ^ 2 ≤
      avg (fun x => D p (u x) (v x)) *
        (2 * avg (fun x => S (u x) (v x)) +
          (1 + sigma p) * avg (fun x => D p (u x) (v x))) := by
  simp only [mean_weighted]
  exact pair_sum Finset.univ (fun _ => 1 / (Fintype.card (Cube n) : ℝ)) u v hp hp'
    (fun _ => div_nonneg zero_le_one (card_pos n).le) hu hv

/-- Either orientation of the split has the same total mixed cost. -/
theorem mix_identity (p : ℝ) (f : Cube (n+1) → ℝ) (b : Bool) :
    let u := noise (1 - 2 * p) (slice f (!b))
    let v := noise (1 - 2 * p) (slice f b)
    avg (fun x => D p (u x) (v x)) + avg (fun x => S (u x) (v x)) =
      avg (fun x => H (noise (1 - 2 * p) f x)) := by
  dsimp only
  rw [← avg_add, avg_split (fun x => H (noise (1 - 2 * p) f x)), ← mean_half]
  apply congrArg avg
  funext x
  unfold D
  rw [sub_add_cancel, noise_slice, noise_slice]
  cases b <;> simp only [Bool.not_false, Bool.not_true]
  · rw [add_comm (p * noise _ (slice f true) x), add_comm (H _)]
  · rw [add_comm (p * noise _ (slice f false) x)]

/-- The two conclusions of the averaged pair inequality, in normalized form. -/
theorem normalized_mix {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hσ : 0 < sigma p)
    {f : Cube (n + 1) → ℝ} (hf : Boolean f) (b : Bool) :
    let y := Y p (slice f b)
    let z := Y p (slice f (!b))
    let x := (avg (slice f b) - avg (slice f (!b))) / 2
    (y + z) / 2 ≤ Y p f ∧
      ((y + z) / 2) ^ 2 + (x - sigma p * (y - z)) ^ 2 ≤
      Y p f ^ 2 + sigma p * (Y p f - (y + z) / 2) ^ 2 := by
  let g := slice f b
  let h := slice f (!b)
  let u := noise (1 - 2 * p) h
  let v := noise (1 - 2 * p) g
  have hg : Boolean g := boolean_slice hf b
  have hh : Boolean h := boolean_slice hf (!b)
  have hlo : -1 ≤ 1 - 2 * p := by linarith only [hp']
  have hhi : 1 - 2 * p ≤ 1 := by linarith only [hp]
  have hpair := pair_avg hp hp' u v
    (noise_mem hlo hhi hh.mem) (noise_mem hlo hhi hg.mem)
  have hs : avg (fun t => S (u t) (v t)) = 2 * sigma p * ((Y p g + Y p h) / 2) := by
    unfold S
    rw [mean_half]
    dsimp only [u, v]
    rw [avg_H hσ, avg_H hσ]
    ring
  have hd : avg (fun t => D p (u t) (v t)) =
      2 * sigma p * (Y p f - (Y p g + Y p h) / 2) := by
    have he : avg (fun t => D p (u t) (v t)) + avg (fun t => S (u t) (v t)) =
        avg (fun t => H (noise (1 - 2 * p) f t)) := mix_identity p f b
    rw [hs, avg_H hσ] at he
    linarith only [he]
  have hw : avg (fun t => W (v t) - W (u t)) =
      2 * ((avg g - avg h) / 2) - 2 * sigma p * (Y p g - Y p h) := by
    rw [avg_sub]
    dsimp only [v, u]
    rw [avg_W hp hp' hσ hg, avg_W hp hp' hσ hh]
    ring
  rw [hd, hs, hw] at hpair
  exact removal_normalize (x := (avg g - avg h) / 2) (b := Y p f)
    (y := Y p g) (z := Y p h) hσ hpair.1 hpair.2

/-! ## A coordinate with a small split -/

/-- Exchange the first two bits, leaving the other bits in order. -/
def switchBits (x : Cube (n+2)) : Cube (n+2) :=
  prepend (x (0 : Fin (n+1)).succ) (prepend (x 0) (fun i : Fin n => x i.succ.succ))

@[simp] theorem switch_prepend (b c : Bool) (x : Cube n) :
    switchBits (prepend b (prepend c x)) = prepend c (prepend b x) := by
  simp only [switchBits, prepend_zero, prepend_succ]

theorem switch_twice (x : Cube (n+2)) : switchBits (switchBits x) = x := by
  obtain ⟨⟨b,y⟩, rfl⟩ := (glue (n+1)).surjective x
  obtain ⟨⟨c,z⟩, rfl⟩ := (glue n).surjective y
  change switchBits (switchBits (prepend b (prepend c z))) = prepend b (prepend c z)
  rw [switch_prepend, switch_prepend]

def exchange (n : ℕ) : Cube (n+2) ≃ Cube (n+2) where
  toFun := switchBits
  invFun := switchBits
  left_inv := switch_twice
  right_inv := switch_twice

theorem weight_exchange (ρ : ℝ) (x y : Cube (n+2)) :
    weight ρ (exchange n x) (exchange n y) = weight ρ x y := by
  obtain ⟨⟨b,x'⟩, rfl⟩ := (glue (n+1)).surjective x
  obtain ⟨⟨c,u⟩, rfl⟩ := (glue n).surjective x'
  obtain ⟨⟨d,y'⟩, rfl⟩ := (glue (n+1)).surjective y
  obtain ⟨⟨e,v⟩, rfl⟩ := (glue n).surjective y'
  change weight ρ (switchBits (prepend b (prepend c u))) (switchBits (prepend d (prepend e v))) =
    weight ρ (prepend b (prepend c u)) (prepend d (prepend e v))
  simp only [switch_prepend, weight_prepend]
  ring

theorem avg_exchange (f : Cube (n+2) → ℝ) :
    avg (fun x => f (exchange n x)) = avg f := by
  unfold avg
  rw [(exchange n).sum_comp f]

theorem cost_exchange (f : Cube (n+2) → ℝ) (p : ℝ) :
    Y p (fun x => f (exchange n x)) = Y p f := by
  have he (ρ : ℝ) (x : Cube (n+2)) :
      noise ρ (fun y => f (exchange n y)) x = noise ρ f (exchange n x) := by
    unfold noise
    rw [← (exchange n).sum_comp (fun z => weight ρ (exchange n x) z * f z)]
    simp only [weight_exchange]
  unfold Y
  simp only [he]
  rw [avg_exchange (fun x => H (noise (1 - 2 * p) f x))]

private def Small (f : Cube (n+1) → ℝ) : Prop :=
  avg (slice f false) - avg (slice f true) ≤ 1 / 2 ∧
  avg (slice f true) - avg (slice f false) ≤ 1 / 2

private lemma two_directions {a b c d : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) :
    ((a + b) / 2 - (c + d) / 2 ≤ 1 / 2 ∧
     (c + d) / 2 - (a + b) / 2 ≤ 1 / 2) ∨
    ((a + c) / 2 - (b + d) / 2 ≤ 1 / 2 ∧
     (b + d) / 2 - (a + c) / 2 ≤ 1 / 2) := by
  by_cases h₁ : (a + b) / 2 - (c + d) / 2 ≤ 1 / 2
  · by_cases h₂ : (c + d) / 2 - (a + b) / 2 ≤ 1 / 2
    · exact Or.inl ⟨h₁, h₂⟩
    · right
      constructor <;> linarith only [h₂, ha.1, hb.1, hc.2, hd.2]
  · right
    constructor <;> linarith only [h₁, ha.2, hb.2, hc.1, hd.1]

private theorem choose_bit {f : Cube (n+2) → ℝ} (hf : Boolean f) :
    Small f ∨ Small (fun x => f (exchange n x)) := by
  have h (b c : Bool) := mean_unit (boolean_slice (boolean_slice hf b) c)
  have hr := two_directions (h false false) (h false true) (h true false) (h true true)
  unfold Small
  rw [mean_slice (slice f false), mean_slice (slice f true)]
  rw [mean_slice (slice (fun x => f (exchange n x)) false),
      mean_slice (slice (fun x => f (exchange n x)) true)]
  simpa only [slice, exchange, Equiv.coe_fn_mk, switch_prepend] using hr

/-! ## Base cases and induction -/

private lemma avg_empty (f : Cube 0 → ℝ) (x : Cube 0) : avg f = f x := by
  have he : f = fun _ => f x := funext (fun y => congrArg f (Subsingleton.elim y x))
  calc
    avg f = avg (fun _ : Cube 0 => f x) := congrArg avg he
    _ = _ := avg_const 0 _

private lemma noise_empty (ρ : ℝ) (f : Cube 0 → ℝ) (x : Cube 0) :
    noise ρ f x = f x := by
  have he : ∀ y, f y = f x := fun y => congrArg f (Subsingleton.elim y x)
  calc
    noise ρ f x = ∑ y, weight ρ x y * f x :=
      Finset.sum_congr rfl (fun y _ => congrArg (fun t => weight ρ x y * t) (he y))
    _ = _ := by rw [← Finset.sum_mul, weight_sum, one_mul]

lemma root_sum_sq {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (Real.sqrt p + Real.sqrt (1 - p)) ^ 2 = 1 + 2 * sigma p := by
  unfold sigma
  rw [add_sq, Real.sq_sqrt hp, Real.sq_sqrt (sub_nonneg.mpr hp'), Real.sqrt_mul hp]
  ring

private theorem cost_one_bit {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hσ : 0 < sigma p) (hσ' : sigma p ≤ 202 / 1000) :
    (2 * sigma p) * (45 / 100) ≤ (H p + H (1 - p)) / 2 := by
  have hs : (1 + 9 / 10 * sigma p) ^ 2 ≤ (Real.sqrt p + Real.sqrt (1-p)) ^ 2 := by
    rw [root_sum_sq hp hp']
    linarith only [mul_nonneg hσ.le (sub_nonneg.mpr hσ'), hσ]
  have h : 1 + 9 / 10 * sigma p ≤ Real.sqrt p + Real.sqrt (1-p) := by
    apply le_of_mul_le_mul_right _ (show
      0 < 1 + 9 / 10 * sigma p + (Real.sqrt p + Real.sqrt (1-p)) by positivity)
    linarith only [hs]
  unfold H
  rw [show 1 - (1 - p) = p by ring]
  linarith only [h]

private theorem zero_dim {p : ℝ} {B : ℝ → ℝ} (hB : Refined (sigma p) B)
    {f : Cube 0 → ℝ} (hf : Boolean f) : B (avg f) ≤ Y p f := by
  let x : Cube 0 := fun _ => false
  unfold Y
  rw [avg_empty f x, avg_empty _ x, noise_empty]
  rcases hf x with h | h <;> simp [h, hB.zero, hB.one, H]

private theorem one_dim {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hσ : 0 < sigma p) (hσ' : sigma p ≤ 202 / 1000)
    {B : ℝ → ℝ} (hB : Refined (sigma p) B)
    {f : Cube 1 → ℝ} (hf : Boolean f) : B (avg f) ≤ Y p f := by
  let x : Cube 0 := fun _ => false
  have hs := cost_one_bit hp hp' hσ hσ'
  have hc := mul_le_mul_of_nonneg_left hB.center (show 0 ≤ 2 * sigma p by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2 * sigma p by positivity)
  rw [← avg_H hσ, mean_slice f, avg_empty (slice f false) x, avg_empty (slice f true) x,
    avg_split (fun t => H (noise (1 - 2 * p) f t))]
  rw [avg_empty (fun z => H (noise (1 - 2 * p) f (prepend false z))) x,
      avg_empty (fun z => H (noise (1 - 2 * p) f (prepend true z))) x]
  simp only [noise_slice, Bool.not_true, Bool.not_false, noise_empty]
  have h0 : slice f false x = 0 ∨ slice f false x = 1 := boolean_slice hf false x
  have h1 : slice f true x = 0 ∨ slice f true x = 1 := boolean_slice hf true x
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · simp [h0, h1, hB.zero, H]
  · simpa only [h0, h1, add_zero, zero_add, mul_zero, mul_one] using hc.trans hs
  · simp only [h0, h1, add_zero, zero_add, mul_one, mul_zero]
    rw [add_comm (H (1 - p))]
    exact hc.trans hs
  · norm_num [h0, h1, hB.one, H, show (1 : ℝ) - p + p = 1 by ring]

private theorem step_oriented {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hσ : 0 < sigma p) (hσ' : sigma p ≤ 202 / 1000)
    {B : ℝ → ℝ} (hB : Refined (sigma p) B)
    {f : Cube (n+1) → ℝ} (hf : Boolean f) (b : Bool)
    (hord : avg (slice f (!b)) ≤ avg (slice f b))
    (hdiff : avg (slice f b) - avg (slice f (!b)) ≤ 1 / 2)
    (ih : ∀ g : Cube n → ℝ, Boolean g → B (avg g) ≤ Y p g) :
    B (avg f) ≤ Y p f := by
  let g := slice f b
  let h := slice f (!b)
  let x := (avg g - avg h) / 2
  let m := avg f
  have hg : Boolean g := boolean_slice hf b
  have hh : Boolean h := boolean_slice hf (!b)
  have hmean : m = (avg g + avg h) / 2 := by
    dsimp only [m, g, h]
    cases b
    · exact mean_slice f
    · rw [mean_slice f]
      simp only [Bool.not_true]
      ring
  have hplus : m + x = avg g := by dsimp only [x]; linarith only [hmean]
  have hminus : m - x = avg h := by dsimp only [x]; linarith only [hmean]
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hord) (by norm_num)
  have hx' : x ≤ 1 / 4 := by
    have hdiff' : avg g - avg h ≤ 1 / 2 := hdiff
    dsimp only [x]
    linarith only [hdiff']
  have hgu := mean_unit hg
  have hhu := mean_unit hh
  have hl : x ≤ m := by linarith only [hminus, hhu.1]
  have hr : x ≤ 1 - m := by linarith only [hplus, hgu.2]
  have huh := hB.lower _ hgu.1 hgu.2
  have hvh := hB.lower _ hhu.1 hhu.2
  have hU : 0 ≤ B (avg g) := (mul_nonneg hgu.1 (sub_nonneg.mpr hgu.2)).trans huh
  have hV : 0 ≤ B (avg h) := (mul_nonneg hhu.1 (sub_nonneg.mpr hhu.2)).trans hvh
  have hsum : x ≤ B (avg g) + B (avg h) :=
    profile_sum_lower hx hx' hl hr (by rw [hplus]; exact huh) (by rw [hminus]; exact hvh)
  have ha := hB.comparison m x hx hl hr
  rw [hplus, hminus] at ha
  have hm := normalized_mix hp hp' hσ hf b
  exact refined_step hσ.le hσ' hx hU hV hsum (ih g hg) (ih h hh) hm.1 hm.2 ha

private theorem step_small {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hσ : 0 < sigma p) (hσ' : sigma p ≤ 202 / 1000)
    {B : ℝ → ℝ} (hB : Refined (sigma p) B)
    {f : Cube (n+1) → ℝ} (hf : Boolean f) (hs : Small f)
    (ih : ∀ g : Cube n → ℝ, Boolean g → B (avg g) ≤ Y p g) :
    B (avg f) ≤ Y p f := by
  rcases le_total (avg (slice f false)) (avg (slice f true)) with h | h
  · exact step_oriented hp hp' hσ hσ' hB hf true h hs.2 ih
  · exact step_oriented hp hp' hσ hσ' hB hf false h hs.1 ih

/-- Lemma 4 on every finite Boolean cube, in units of σ. -/
theorem refined_normalized {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hσ : 0 < sigma p) (hσ' : sigma p ≤ 202 / 1000)
    {B : ℝ → ℝ} (hB : Refined (sigma p) B)
    {f : Cube n → ℝ} (hf : Boolean f) :
    B (avg f) ≤ Y p f := by
  induction n with
  | zero => exact zero_dim hB hf
  | succ k ih =>
    cases k with
    | zero => exact one_dim hp hp' hσ hσ' hB hf
    | succ j =>
      have ih' : ∀ g : Cube (j+1) → ℝ, Boolean g → B (avg g) ≤ Y p g :=
        fun g hg => by apply ih; exact hg
      rcases choose_bit hf with h | h
      · exact step_small hp hp' hσ hσ' hB hf h ih'
      · have ht : Boolean (fun x => f (exchange j x)) := fun x => hf _
        have he := step_small hp hp' hσ hσ' hB ht h ih'
        rw [avg_exchange, cost_exchange] at he
        exact he

/-- The unscaled conclusion Z(e) ≥ σ B(m) from Lemma 4. -/
theorem refined {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hσ : 0 < sigma p) (hσ' : sigma p ≤ 202 / 1000)
    {B : ℝ → ℝ} (hB : Refined (sigma p) B)
    {f : Cube n → ℝ} (hf : Boolean f) :
    sigma p * B (avg f) ≤ avg (fun x =>
      Real.sqrt (1 - noise (1 - 2 * p) f x) - (1 - noise (1 - 2 * p) f x)) := by
  have ht := mul_le_mul_of_nonneg_left (refined_normalized hp hp' hσ hσ' hB hf)
    (show 0 ≤ 2 * sigma p by positivity)
  rw [← avg_H hσ] at ht
  unfold H at ht
  rw [avg_mul] at ht
  linarith only [ht]


/-! ## Near a dictator (Section 6.3) -/

/-- Probability of disagreement under the uniform measure. -/
def disagreement (f g : Cube n → ℝ) : ℝ :=
  avg (fun x => if f x = g x then 0 else 1)

theorem disagreement_nonneg (f g : Cube n → ℝ) : 0 ≤ disagreement f g := by
  unfold disagreement avg
  exact div_nonneg (Finset.sum_nonneg fun _ _ => by split <;> norm_num) (card_pos n).le

private def error (f : Cube (n+1) → ℝ) (b : Bool) : Cube n → ℝ :=
  fun x => 1 - slice f b x

private lemma error_boolean {f : Cube (n+1) → ℝ} (hf : Boolean f) (b : Bool) :
    Boolean (error f b) := by
  intro x
  unfold error
  rcases boolean_slice hf b x with h | h <;> simp [h]

private lemma error_means {f : Cube (n+1) → ℝ} (hf : Boolean f)
    (hb : Balanced f) (b : Bool) :
    avg (slice f (!b)) = disagreement f (coordinate 0 b) ∧
    avg (error f b) = disagreement f (coordinate 0 b) := by
  have h0 (c : Bool) : (fun x : Cube n =>
      if f (prepend c x) = coordinate 0 b (prepend c x) then (0 : ℝ) else 1) =
      (if c = b then error f c else slice f c) := by
    funext x
    simp only [coordinate, prepend_zero]
    by_cases hc : c = b
    · rw [if_pos hc, if_pos hc]
      unfold error slice
      rcases hf (prepend c x) with h | h <;> simp [h]
    · rw [if_neg hc, if_neg hc]
      unfold slice
      rcases hf (prepend c x) with h | h <;> simp [h]
  unfold Balanced at hb
  rw [mean_slice] at hb
  unfold disagreement
  rw [avg_split, h0, h0]
  have he (c : Bool) : avg (error f c) = 1 - avg (slice f c) := by
    change avg (fun x => 1 - slice f c x) = _
    rw [avg_sub, avg_const]
  cases b <;> simp [he] <;> constructor <;> linarith only [hb]

private lemma two_roots (f : Cube (n+1) → ℝ) (ρ : ℝ) (b : Bool) :
    2 * half ρ f = avg (fun x => Real.sqrt (noise ρ f (prepend b x)) +
      Real.sqrt (noise ρ f (prepend (!b) x))) := by
  unfold half score
  rw [avg_split (fun t => Real.sqrt (noise ρ f t)), avg_add]
  cases b <;> simp only [Bool.not_false, Bool.not_true] <;> ring

private theorem gain {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f : Cube (n+1) → ℝ} (hf : Boolean f) (hb : Balanced f) (b : Bool) :
    let C := Real.sqrt p + Real.sqrt (1 - p)
    let v := noise (1 - 2 * p) (error f b)
    C * avg (fun x => Real.sqrt (1 - v x) - (1 - v x)) -
      2 * (C - 1) * disagreement f (coordinate 0 b) ≤ 2 * half (1 - 2 * p) f - C := by
  let C := Real.sqrt p + Real.sqrt (1 - p)
  let u := noise (1 - 2 * p) (slice f (!b))
  let v := noise (1 - 2 * p) (error f b)
  have hlo : -1 ≤ 1 - 2 * p := by linarith only [hp']
  have hhi : 1 - 2 * p ≤ 1 := by linarith only [hp]
  have hpoint (x : Cube n) :
      C * Real.sqrt (1 - v x) + (2 - C) * u x ≤
      Real.sqrt (noise (1 - 2 * p) f (prepend b x)) +
      Real.sqrt (noise (1 - 2 * p) f (prepend (!b) x)) := by
    have hu : 0 ≤ u x ∧ u x ≤ 1 := noise_mem hlo hhi (boolean_slice hf (!b)).mem x
    have hv : 0 ≤ v x ∧ v x ≤ 1 := noise_mem hlo hhi (error_boolean hf b).mem x
    have he : noise (1 - 2 * p) (slice f b) x = 1 - v x := by
      change _ = 1 - noise (1-2*p) (fun y => 1 - slice f b y) x
      rw [noise_compl]
      ring
    rw [noise_slice, noise_slice, Bool.not_not, he, add_comm ((1 - p) *
        noise (1 - 2 * p) (slice f (!b)) x)]
    exact error_pair hp hp' hu.1 hu.2 hv.1 hv.2
  have h := avg_mono hpoint
  rw [avg_add, avg_mul, avg_mul, ← two_roots] at h
  have hu : avg u = disagreement f (coordinate 0 b) :=
    (avg_noise _ _).trans (error_means hf hb b).1
  have hv : avg v = disagreement f (coordinate 0 b) :=
    (avg_noise _ _).trans (error_means hf hb b).2
  rw [hu] at h
  change C * avg (fun x => Real.sqrt (1 - v x) - (1 - v x)) -
      2 * (C - 1) * disagreement f (coordinate 0 b) ≤ 2 * half (1 - 2 * p) f - C
  rw [avg_sub, avg_sub (fun _ => 1) v, avg_const, hv]
  linarith only [h]

private theorem near_head {cap p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hσ : 0 < sigma p) (hσ' : sigma p ≤ 1 / 800)
    {B : ℝ → ℝ} (hB : Refined (sigma p) B)
    (hR : ∀ t : ℝ, 0 < t → t ≤ cap → 2 * t < B t)
    {f : Cube (n+1) → ℝ} (hf : Boolean f) (hb : Balanced f) (b : Bool)
    (hd : 0 < disagreement f (coordinate 0 b))
    (hd' : disagreement f (coordinate 0 b) ≤ cap) :
    benchmark (1 - 2 * p) < half (1 - 2 * p) f := by
  have hZ := refined hp hp' hσ (by linarith only [hσ']) hB (error_boolean hf b)
  rw [(error_means hf hb b).2] at hZ
  have hstrict := mul_lt_mul_of_pos_left (hR _ hd hd') hσ
  rw [show sigma p * (2 * disagreement f (coordinate 0 b)) =
      2 * sigma p * disagreement f (coordinate 0 b) by ring] at hstrict
  have hc : 1 ≤ Real.sqrt p + Real.sqrt (1 - p) := by
    apply le_of_mul_le_mul_right _ (show 0 < 1 + (Real.sqrt p + Real.sqrt (1-p)) by positivity)
    linarith only [root_sum_sq hp hp', hσ]
  unfold benchmark target
  rw [show (1 - (1 - 2 * p)) / 2 = p by ring, show (1 + (1 - 2 * p)) / 2 = 1 - p by ring]
  exact strict_gain hd hσ hc (root_sum_sq hp hp') (hstrict.trans_le hZ) (gain hp hp' hf hb b)

/-- Change of coordinates carrying any specified bit to the first. -/
def move (i : Fin (n+1)) : Cube (n+1) ≃ Cube (n+1) where
  toFun x j := x (Equiv.swap 0 i j)
  invFun x j := x (Equiv.swap 0 i j)
  left_inv x := by funext j; simp
  right_inv x := by funext j; simp

theorem avg_move (i : Fin (n+1)) (f : Cube (n+1) → ℝ) :
    avg (fun x => f (move i x)) = avg f := by
  unfold avg
  rw [(move i).sum_comp f]

theorem half_move (i : Fin (n+1)) (f : Cube (n+1) → ℝ) (ρ : ℝ) :
    half ρ (fun x => f (move i x)) = half ρ f := by
  have hw (x y : Cube (n+1)) : weight ρ (move i x) (move i y) = weight ρ x y :=
    Equiv.prod_comp (Equiv.swap 0 i) (fun j => bitWeight ρ (x j) (y j))
  have hn (x : Cube (n+1)) :
      noise ρ (fun y => f (move i y)) x = noise ρ f (move i x) := by
    unfold noise
    rw [← (move i).sum_comp (fun z => weight ρ (move i x) z * f z)]
    simp only [hw]
  unfold half score
  simp only [hn]
  exact avg_move i (fun x => Real.sqrt (noise ρ f x))

theorem disagreement_move (i : Fin (n+1)) (f : Cube (n+1) → ℝ) (b : Bool) :
    disagreement (fun x => f (move i x)) (coordinate 0 b) = disagreement f (coordinate i b) := by
  have hc (x : Cube (n+1)) : coordinate i b (move i x) = coordinate 0 b x := by
    change (if x (Equiv.swap 0 i i) = b then (1 : ℝ) else 0) = _
    rw [Equiv.swap_apply_right]
    rfl
  unfold disagreement
  rw [← avg_move i (fun x => if f x = coordinate i b x then (0 : ℝ) else 1)]
  simp only [hc]

/-- Proposition 1, conditional only on a refined scalar profile and its
small-mean bound. The dictator may have either sign on any coordinate. -/
theorem near_dictator {cap p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hσ : 0 < sigma p) (hσ' : sigma p ≤ 1 / 800)
    {B : ℝ → ℝ} (hB : Refined (sigma p) B)
    (hR : ∀ t : ℝ, 0 < t → t ≤ cap → 2 * t < B t)
    {f : Cube n → ℝ} (hf : Boolean f) (hb : Balanced f) (i : Fin n) (b : Bool)
    (hd : 0 < disagreement f (coordinate i b))
    (hd' : disagreement f (coordinate i b) ≤ cap) :
    benchmark (1 - 2 * p) < half (1 - 2 * p) f := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    have hg : Boolean (fun x => f (move i x)) := fun x => hf _
    have hbal : Balanced (fun x => f (move i x)) := (avg_move i f).trans hb
    have h := near_head hp hp' hσ hσ' hB hR hg hbal b
    rw [disagreement_move, half_move] at h
    exact h hd hd'

/-- The same conclusion directly in terms of the correlation ρ. -/
theorem near_dictator_rho {cap ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hs : Real.sqrt (1 - ρ ^ 2) ≤ 1 / 400)
    {B : ℝ → ℝ} (hB : Refined (sigma ((1 - ρ) / 2)) B)
    (hR : ∀ t : ℝ, 0 < t → t ≤ cap → 2 * t < B t)
    {f : Cube n → ℝ} (hf : Boolean f) (hb : Balanced f) (i : Fin n) (b : Bool)
    (hd : 0 < disagreement f (coordinate i b))
    (hd' : disagreement f (coordinate i b) ≤ cap) :
    benchmark ρ < half ρ f := by
  let p := (1 - ρ) / 2
  have hp : 0 < p := by dsimp only [p]; linarith only [hρ']
  have hp' : p < 1 := by dsimp only [p]; linarith only [hρ]
  have hσ : 0 < sigma p := Real.sqrt_pos.2 (mul_pos hp (sub_pos.mpr hp'))
  have he : 1 - ρ ^ 2 = (2 * sigma p) ^ 2 := by
    rw [mul_pow, show sigma p ^ 2 = p * (1 - p) from
      Real.sq_sqrt (mul_nonneg hp.le (sub_nonneg.mpr hp'.le))]
    dsimp only [p]
    ring
  rw [he, Real.sqrt_sq (by positivity)] at hs
  have hσ' : sigma p ≤ 1 / 800 := by linarith only [hs]
  have h := near_dictator hp.le hp'.le hσ hσ' hB hR hf hb i b hd hd'
  rw [show 1 - 2 * p = ρ by dsimp only [p]; ring] at h
  exact h

/-! ## A closed analytic profile for the high-correlation branch

The range required by Theorem 6 is smaller than that used in Proposition 1.
For this purpose a single rational profile suffices. This gives a direct
proof without any numerical verification of the removal profiles.
-/

def ratio (t : ℝ) : ℝ := (1 - t) * (6 / 5 + (11 / 10) / (1 + 20 * t))

def simple (t : ℝ) : ℝ := t * ratio t

private def curvature (m : ℝ) : ℝ :=
  6 / 5 + (231 / 10) / ((1 + 20 * m) * (1 + 40 * m))

private lemma ratio_decreasing {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    ratio t ≤ ratio s := by
  have ht0 := hs.trans hst
  unfold ratio
  refine mul_le_mul (by linarith only [hst]) ?_ (by positivity) (by linarith only [hst, ht])
  exact add_le_add le_rfl
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hst]))

private theorem simple_lower (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * (1 - t) ≤ simple t := by
  unfold simple ratio
  apply mul_le_mul_of_nonneg_left _ ht
  have h : 1 ≤ 6 / 5 + (11 / 10) / (1 + 20 * t) := by
    linarith only [show 0 ≤ (11 / 10) / (1 + 20 * t) by positivity]
  exact le_mul_of_one_le_right (sub_nonneg.mpr ht') h

private theorem simple_slope {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    simple v - simple u ≤ (23 / 10) * (v - u) := by
  have hh := ratio_decreasing hu huv hv
  have h := ratio_decreasing (s := 0) le_rfl (hu.trans huv) hv
  rw [show ratio 0 = 23 / 10 by norm_num [ratio]] at h
  unfold simple
  linarith only [mul_le_mul_of_nonneg_left hh hu,
    mul_le_mul_of_nonneg_right h (sub_nonneg.mpr huv)]

set_option maxHeartbeats 1000000 in
private theorem simple_difference {m x : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) (hl : x ≤ m) :
    simple m - (simple (m+x) + simple (m-x))/2 ≤ x^2 * curvature m := by
  have h₀ : 0 < 1 + 20*m := by positivity
  have h₁ : 0 < 1 + 20*(m+x) := by positivity
  have h₂ : 0 < 1 + 20*(m-x) := by linarith only [hl]
  have h₃ : 0 < 1 + 40*m := by positivity
  have hden : (1 + 20*m) * (1 + 40*m) ≤
      (1 + 20*m) * ((1 + 20*(m+x)) * (1 + 20*(m-x))) := by
    apply mul_le_mul_of_nonneg_left _ h₀.le
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (add_nonneg hm hx)]
  calc
    _ = x^2 * (6 / 5 + (231 / 10) /
        ((1 + 20*m) * ((1 + 20*(m+x)) * (1 + 20*(m-x))))) := by
      unfold simple ratio
      field_simp [h₀.ne', h₁.ne', h₂.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (mul_pos h₀ h₃) hden))
      (sq_nonneg _)

set_option maxHeartbeats 1000000 in
/-- After clearing denominators the margin splits into two positive
quadratics, one of which is multiplied by m³. -/
private theorem curvature_bound {m : ℝ} (hm : 0 ≤ m) :
    2 * simple m * curvature m ≤ 49 / 50 := by
  have h₀ : 0 < 1 + 20 * m := by positivity
  have h₁ : 0 < 1 + 40 * m := by positivity
  have ha : 0 ≤ 2304000 * m^2 - 1910400 * m + 465280 := by
    linarith only [sq_nonneg (480 * m - 199)]
  have hb : 0 ≤ 28709 * m^2 - 1669 * m + 49 := by
    linarith only [sq_nonneg (57418 * m - 1669)]
  apply sub_nonneg.mp
  apply le_of_mul_le_mul_left _ (show 0 < 50 * (1 + 20*m)^2 * (1 + 40*m) by positivity)
  rw [mul_zero]
  calc
    0 ≤ m^3 * (2304000 * m^2 - 1910400 * m + 465280) + (28709 * m^2 - 1669 * m + 49) :=
      add_nonneg (mul_nonneg (by positivity) ha) hb
    _ = _ := by
      unfold simple ratio curvature
      field_simp [h₀.ne', h₁.ne']
      ring

private theorem profile_comparison {σ m x : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 1/800)
    (hx : 0 ≤ x) (hl : x ≤ m) (hr : x ≤ 1 - m) :
    simple m ^ 2 + σ * (simple m - (simple (m+x) + simple (m-x))/2)^2 ≤
      ((simple (m+x) + simple (m-x))/2)^2 +
      (x - σ * (simple (m+x) - simple (m-x)))^2 := by
  have hm := hx.trans hl
  have hm' : m ≤ 1 := by linarith only [hr, hx]
  have hpos : 0 ≤ simple m :=
    (mul_nonneg hm (sub_nonneg.mpr hm')).trans (simple_lower m hm hm')
  have hdiff := simple_difference hm hx hl
  have hfirst : simple m ^ 2 + σ * (simple m - (simple (m+x) + simple (m-x))/2)^2 ≤
      ((simple (m+x) + simple (m-x))/2)^2 + (49/50) * x^2 := by
    linarith only [mul_le_mul_of_nonneg_left hdiff hpos,
      mul_le_mul_of_nonneg_right (curvature_bound hm) (sq_nonneg x),
      mul_nonneg (show 0 ≤ 1 - σ by linarith only [hσ'])
        (sq_nonneg (simple m - (simple (m+x) + simple (m-x))/2))]
  have hslope := simple_slope (sub_nonneg.mpr hl) (show m-x ≤ m+x by linarith only [hx])
    (show m+x ≤ 1 by linarith only [hr])
  have hgap : (99/100) * x ≤ x - σ * (simple (m+x) - simple (m-x)) := by
    linarith only [mul_le_mul_of_nonneg_left hslope hσ,
      mul_le_mul_of_nonneg_right hσ' hx, hx]
  have hsq := mul_self_le_mul_self (show 0 ≤ (99/100) * x by positivity) hgap
  linarith only [hfirst, hsq, sq_nonneg x]

theorem simple_refined {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 1/800) :
    Refined σ simple where
  zero := by norm_num [simple]
  one := by norm_num [simple, ratio]
  center := by norm_num [simple, ratio]
  lower := simple_lower
  comparison := fun _ _ hx hl hr => profile_comparison hσ hσ' hx hl hr

theorem simple_gt {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 64) : 2 * t < simple t := by
  have hh : 2 < ratio t :=
    lt_of_lt_of_le (by norm_num [ratio]) (ratio_decreasing ht.le ht' (by norm_num))
  unfold simple
  rw [mul_comm 2 t]
  exact mul_lt_mul_of_pos_left hh ht

/-- An unconditional high-correlation estimate near any signed dictator.
The threshold 1/64 exceeds the 0.008 used to invoke Theorem 6. -/
theorem near_dictator_small {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hs : Real.sqrt (1 - ρ ^ 2) ≤ 1 / 400)
    {f : Cube n → ℝ} (hf : Boolean f) (hb : Balanced f) (i : Fin n) (b : Bool)
    (hd : 0 < disagreement f (coordinate i b))
    (hd' : disagreement f (coordinate i b) ≤ 1 / 64) :
    benchmark ρ < half ρ f := by
  let p := (1 - ρ) / 2
  have hp : 0 < p := by dsimp only [p]; linarith only [hρ']
  have hp' : p < 1 := by dsimp only [p]; linarith only [hρ]
  have hσ : 0 < sigma p := Real.sqrt_pos.2 (mul_pos hp (sub_pos.mpr hp'))
  have he : 1 - ρ ^ 2 = (2 * sigma p) ^ 2 := by
    rw [mul_pow, show sigma p ^ 2 = p * (1 - p) from
      Real.sq_sqrt (mul_nonneg hp.le (sub_nonneg.mpr hp'.le))]
    dsimp only [p]
    ring
  have hσ' : sigma p ≤ 1 / 800 := by
    rw [he, Real.sqrt_sq (by positivity)] at hs
    linarith only [hs]
  exact near_dictator_rho (cap := 1/64) hρ hρ' hs (simple_refined hσ.le hσ')
    (fun _ ht ht' => simple_gt ht ht') hf hb i b hd hd'

end NoiseStability.Removal
