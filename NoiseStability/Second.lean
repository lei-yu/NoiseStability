import NoiseStability.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp second moment of the noisy posterior

The scalar estimate used in Section 12 is proved by tensorization, without an
external Fourier theorem.  On each right-hand side of the recursion the two
functions are the midpoint and half-difference of the sections.  In particular,
the remainder term is a nonnegative multiple of the variance of the
half-difference.  Its vanishing forces rigidity for Boolean functions.
-/

noncomputable section

namespace NoiseStability

namespace Second

variable {n : ℕ}

/-- Attach a new first bit. -/
def prepend (b : Bool) (x : Cube n) : Cube (n+1) :=
  fun i => Fin.cases (motive := fun _ => Bool) b x i

@[simp] theorem prepend_zero (b : Bool) (x : Cube n) : prepend b x 0 = b := by
  simp [prepend]

@[simp] theorem prepend_succ (b : Bool) (x : Cube n) (i : Fin n) :
    prepend b x i.succ = x i := by
  simp [prepend]

def glue (n : ℕ) : Bool × Cube n ≃ Cube (n+1) where
  toFun p := prepend p.1 p.2
  invFun z := (z 0, fun i => z i.succ)
  left_inv := by
    rintro ⟨b, x⟩
    simp
  right_inv := by
    intro z
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem sum_split (f : Cube (n+1) → ℝ) :
    (∑ z, f z) = (∑ x, f (prepend false x)) + ∑ x, f (prepend true x) := by
  rw [← (glue n).sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [glue, Equiv.coe_fn_mk]
  ring

theorem avg_split (f : Cube (n+1) → ℝ) :
    avg f = (avg (fun x => f (prepend false x)) + avg (fun x => f (prepend true x))) / 2 := by
  have hc : (Fintype.card (Cube (n+1)) : ℝ) = 2 * Fintype.card (Cube n) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, two_mul]
      using sum_split (n := n) (fun _ => 1)
  unfold avg
  rw [sum_split f, hc, mul_comm (2 : ℝ), ← div_div]
  ring

theorem weight_prepend (ρ : ℝ) (b c : Bool) (x y : Cube n) :
    weight ρ (prepend b x) (prepend c y) = bitWeight ρ b c * weight ρ x y := by
  unfold weight
  rw [Fin.prod_univ_succ]
  simp only [prepend_zero, prepend_succ]

/-- The even and odd components along the first bit. -/
def mid (f : Cube (n+1) → ℝ) (x : Cube n) : ℝ :=
  (f (prepend false x) + f (prepend true x)) / 2

def diff (f : Cube (n+1) → ℝ) (x : Cube n) : ℝ :=
  (f (prepend false x) - f (prepend true x)) / 2

private theorem avg_halfsum (f g : Cube n → ℝ) :
    (avg f + avg g) / 2 = avg (fun x => (f x + g x) / 2) := by
  have he : (fun x => (f x + g x) / 2) =
      (fun x => (1 / 2 : ℝ) * (f x + g x)) := by
    funext x
    ring
  rw [he, avg_mul, avg_add]
  ring

theorem avg_mid (f : Cube (n+1) → ℝ) : avg (mid f) = avg f := by
  rw [avg_split f, avg_halfsum]
  rfl

theorem noise_prepend (ρ : ℝ) (f : Cube (n+1) → ℝ) (b : Bool) (x : Cube n) :
    noise ρ f (prepend b x) =
      noise ρ (mid f) x + (if b then -ρ else ρ) * noise ρ (diff f) x := by
  unfold noise
  rw [sum_split]
  simp only [weight_prepend, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  cases b <;> simp [bitWeight, mid, diff] <;> ring

def energy (f : Cube n → ℝ) : ℝ := avg (fun x => (f x)^2)

theorem energy_split (f : Cube (n+1) → ℝ) :
    energy f = energy (mid f) + energy (diff f) := by
  unfold energy
  rw [avg_split, avg_halfsum, ← avg_add]
  apply congrArg avg
  funext x
  unfold mid diff
  ring

theorem energy_noise_split (ρ : ℝ) (f : Cube (n+1) → ℝ) :
    energy (noise ρ f) =
      energy (noise ρ (mid f)) + ρ ^ 2 * energy (noise ρ (diff f)) := by
  unfold energy
  rw [avg_split, avg_halfsum, ← avg_mul, ← avg_add]
  apply congrArg avg
  funext x
  simp only [noise_prepend, Bool.false_eq_true, ↓reduceIte]
  ring

def variance (f : Cube n → ℝ) : ℝ := energy f - (avg f)^2

theorem variance_identity (f : Cube n → ℝ) :
    variance f = avg (fun x => (f x - avg f)^2) := by
  have h : (fun x => (f x - avg f)^2) =
      fun x => ((f x)^2 + (-(2 * avg f)) * f x) + (avg f)^2 := by
    funext x
    ring
  rw [h, avg_add, avg_add, avg_const, avg_mul]
  unfold variance energy
  ring

theorem variance_nonneg (f : Cube n → ℝ) : 0 ≤ variance f := by
  rw [variance_identity]
  unfold avg
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem constant_of_variance_zero {f : Cube n → ℝ} (h : variance f = 0) (x : Cube n) :
    f x = avg f := by
  rw [variance_identity] at h
  have hn : (Fintype.card (Cube n) : ℝ) ≠ 0 := (card_pos n).ne'
  have hsum : (∑ y, (f y - avg f)^2) = 0 := (div_eq_zero_iff.mp h).resolve_right hn
  have hz : (f x - avg f)^2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (f y - avg f))).mp hsum x
      (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- The remainder in the mean-square contraction inequality. -/
def gap (ρ : ℝ) (f : Cube n → ℝ) : ℝ :=
  ρ^2 * energy f + (1 - ρ^2) * (avg f)^2 - energy (noise ρ f)

/-- Tensorization with the exact nonnegative remainder at every split. -/
theorem gap_split (ρ : ℝ) (f : Cube (n+1) → ℝ) :
    gap ρ f = gap ρ (mid f) + ρ^2 * (gap ρ (diff f) + (1 - ρ^2) * variance (diff f)) := by
  unfold gap variance
  rw [energy_split f, energy_noise_split ρ f, avg_mid]
  ring

private theorem cube_zero (f : Cube 0 → ℝ) : f = fun _ => f (fun _ => false) := by
  funext x
  exact congrArg f (Subsingleton.elim _ _)

private theorem noise_fixed (ρ c : ℝ) :
    noise ρ (fun _ : Cube n => c) = fun _ => c := by
  funext x
  unfold noise
  rw [← Finset.sum_mul, weight_sum, one_mul]

theorem gap_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (f : Cube n → ℝ) :
    0 ≤ gap ρ f := by
  induction n with
  | zero =>
    rw [cube_zero f]
    simp only [gap, energy, noise_fixed, avg_const]
    apply le_of_eq
    ring
  | succ k ih =>
    rw [gap_split]
    exact add_nonneg (ih _) (mul_nonneg (sq_nonneg _)
      (add_nonneg (ih _) (mul_nonneg (by nlinarith) (variance_nonneg _))))

private theorem zero_parts {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    {f : Cube (n+1) → ℝ} (h : gap ρ f = 0) :
    gap ρ (mid f) = 0 ∧ variance (diff f) = 0 := by
  rw [gap_split] at h
  have hm := gap_nonneg hρ.le hρ'.le (mid f)
  have hd := gap_nonneg hρ.le hρ'.le (diff f)
  have ht : 0 < 1-ρ^2 := by nlinarith
  have hp : 0 < ρ^2 := by nlinarith
  have h1 := mul_nonneg hp.le hd
  have h2 := mul_nonneg (mul_nonneg hp.le ht.le) (variance_nonneg (diff f))
  have hz : ρ^2 * (1-ρ^2) * variance (diff f) = 0 := by
    linarith only [h, hm, h1, h2]
  exact ⟨by linarith only [h, hm, h1, h2],
    (mul_eq_zero.mp hz).resolve_left (mul_pos hp ht).ne'⟩

theorem dictator_of_gap_zero {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    {f : Cube n → ℝ} (hf : Boolean f) (hb : Balanced f) (h : gap ρ f = 0) :
    Dictator f := by
  induction n with
  | zero =>
    have h' := hf (fun _ => false)
    unfold Balanced at hb
    rw [cube_zero f, avg_const] at hb
    rcases h' with h' | h' <;> linarith
  | succ k ih =>
    obtain ⟨hm, hv⟩ := zero_parts hρ hρ' h
    have hc := constant_of_variance_zero hv
    by_cases hd : avg (diff f) = 0
    · have he : ∀ x, mid f x = f (prepend false x) ∧ mid f x = f (prepend true x) := by
        intro x
        have hx := (hc x).trans hd
        unfold diff at hx
        unfold mid
        constructor <;> linarith only [hx]
      have hfm : Boolean (mid f) := by
        intro x
        rw [(he x).1]
        exact hf _
      have hbm : Balanced (mid f) := by
        unfold Balanced
        rw [avg_mid]
        exact hb
      obtain ⟨i, c, hi⟩ := ih hfm hbm hm
      refine ⟨i.succ, c, ?_⟩
      intro z
      obtain ⟨⟨b,x⟩, rfl⟩ := (glue k).surjective z
      change f (prepend b x) = if prepend b x i.succ = c then 1 else 0
      rw [prepend_succ, ← hi x]
      cases b
      · exact (he x).1.symm
      · exact (he x).2.symm
    · refine ⟨0, if 0 < avg (diff f) then false else true, ?_⟩
      intro z
      obtain ⟨⟨b,x⟩, rfl⟩ := (glue k).surjective z
      change f (prepend b x) = if prepend b x 0 =
        (if 0 < avg (diff f) then false else true) then 1 else 0
      have hx := hc x
      rw [prepend_zero, ← hx]
      rw [← hx] at hd
      unfold diff at hd ⊢
      rcases hf (prepend false x) with h₀|h₀ <;>
        rcases hf (prepend true x) with h₁|h₁ <;> cases b <;> norm_num [h₀,h₁] at hd ⊢

theorem energy_boolean {f : Cube n → ℝ} (hf : Boolean f) : energy f = avg f := by
  unfold energy
  congr 1
  funext x
  rcases hf x with h|h <;> simp [h]

end Second

/-- The order-two inequality in Section 12. -/
theorem second_moment {n : ℕ} {ρ : ℝ} {f : Cube n → ℝ}
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hf : Boolean f) (hb : Balanced f) :
    avg (fun x => (noise ρ f x)^2) ≤ (((1-ρ)/2)^2+((1+ρ)/2)^2)/2 := by
  have h := Second.gap_nonneg hρ hρ' f
  unfold Second.gap at h
  unfold Balanced at hb
  rw [Second.energy_boolean hf, hb] at h
  change Second.energy (noise ρ f) ≤ _
  linarith only [h]

/-- Equality characterization for the order-two bound, in the nontrivial direction. -/
theorem dictator_of_second_moment_eq {n : ℕ} {ρ : ℝ} {f : Cube n → ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hf : Boolean f) (hb : Balanced f)
    (he : avg (fun x => (noise ρ f x)^2) = (((1-ρ)/2)^2+((1+ρ)/2)^2)/2) :
    Dictator f := by
  apply Second.dictator_of_gap_zero hρ hρ' hf hb
  unfold Balanced at hb
  change Second.energy (noise ρ f) = _ at he
  unfold Second.gap
  rw [Second.energy_boolean hf, hb, he]
  ring

theorem second_moment_strict {n : ℕ} {ρ : ℝ} {f : Cube n → ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hf : Boolean f) (hb : Balanced f) (hd : ¬Dictator f) :
    avg (fun x => (noise ρ f x)^2) < (((1-ρ)/2)^2+((1+ρ)/2)^2)/2 :=
  lt_of_le_of_ne (second_moment hρ.le hρ'.le hf hb)
    (fun h => hd (dictator_of_second_moment_eq hρ hρ' hf hb h))

end NoiseStability
