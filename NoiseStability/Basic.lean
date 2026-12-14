import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Finite cube and the binary symmetric channel

Section 1 and the finite-sum part of Section 2. A bit is encoded as a Bool.
Writing the noise operator as a product kernel lets us use arbitrary finite
sums, with no implicit assumption about independence or any measure instance.
-/
noncomputable section
namespace NoiseStability

abbrev Cube (n : ℕ) := Fin n → Bool

def avg {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card (Cube n) : ℝ)

def bitWeight (ρ : ℝ) (x y : Bool) : ℝ :=
  if x = y then (1 + ρ) / 2 else (1 - ρ) / 2

def weight {n : ℕ} (ρ : ℝ) (x y : Cube n) : ℝ :=
  ∏ i, bitWeight ρ (x i) (y i)

def noise {n : ℕ} (ρ : ℝ) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ y, weight ρ x y * f y

def Boolean {n : ℕ} (f : Cube n → ℝ) : Prop := ∀ x, f x = 0 ∨ f x = 1
def Balanced {n : ℕ} (f : Cube n → ℝ) : Prop := avg f = 1 / 2
def Dictator {n : ℕ} (f : Cube n → ℝ) : Prop :=
  ∃ (i : Fin n) (b : Bool), ∀ x, f x = if x i = b then 1 else 0

def tsallis (α t : ℝ) : ℝ :=
  if α = 1 then t * Real.log t else (t ^ α - t) / (α - 1)

/-- The majorant of Lemma 12, with equalities at the two contacts. -/
def Majorant (α p q : ℝ) : Prop :=
  ∃ A B C D : ℝ, 0 < B ∧ 0 < D ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → tsallis α t ≤ A - B * Real.sqrt t + C*t + D*t^2) ∧
    tsallis α p = A - B * Real.sqrt p + C*p + D*p^2 ∧
    tsallis α q = A - B * Real.sqrt q + C*q + D*q^2

def score {n : ℕ} (φ : ℝ → ℝ) (ρ : ℝ) (f : Cube n → ℝ) : ℝ :=
  avg fun x => φ (noise ρ f x)

def target (φ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (φ ((1 - ρ) / 2) + φ ((1 + ρ) / 2)) / 2

/-- Number of neighbours in the support, for a Boolean indicator. -/
def degree {n : ℕ} (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ i : Fin n, f (Function.update x i (!x i))

/-- Outside boundary moment, the coefficient in (9). -/
def boundary {n : ℕ} (α : ℝ) (f : Cube n → ℝ) : ℝ :=
  avg fun x => if f x = 0 then degree f x ^ α else 0

def half {n : ℕ} (ρ : ℝ) (f : Cube n → ℝ) : ℝ := score Real.sqrt ρ f
def benchmark (ρ : ℝ) : ℝ := target Real.sqrt ρ

variable {n : ℕ}

lemma card_pos (n : ℕ) : (0 : ℝ) < Fintype.card (Cube n) := by
  exact_mod_cast Fintype.card_pos

lemma avg_const (n : ℕ) (c : ℝ) : avg (n := n) (fun _ => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (div_eq_iff (card_pos n).ne').mpr (mul_comm _ _)

lemma avg_mono {f g : Cube n → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (card_pos n).le

lemma avg_add (f g : Cube n → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

lemma avg_sub (f g : Cube n → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

lemma avg_mul (c : ℝ) (f : Cube n → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  unfold avg
  rw [← Finset.mul_sum, mul_div_assoc]

lemma bitWeight_sum (ρ : ℝ) (x : Bool) : ∑ y, bitWeight ρ x y = 1 := by
  cases x <;> simp [Fintype.sum_bool, bitWeight] <;> ring

lemma weight_sum (ρ : ℝ) (x : Cube n) : ∑ y, weight ρ x y = 1 := by
  have H := Fintype.prod_sum (ι := Fin n) (κ := fun _ => Bool)
    (fun i b => bitWeight ρ (x i) b)
  simpa only [bitWeight_sum, Finset.prod_const_one, weight] using H.symm

lemma weight_comm (ρ : ℝ) (x y : Cube n) : weight ρ x y = weight ρ y x := by
  unfold weight
  apply Finset.prod_congr rfl
  intro i _
  simp [bitWeight, eq_comm]

lemma avg_noise (ρ : ℝ) (f : Cube n → ℝ) : avg (noise ρ f) = avg f := by
  unfold avg noise
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_mul]
  simp_rw [fun x => weight_comm ρ x y]
  rw [weight_sum, one_mul]

lemma weight_nonneg {ρ : ℝ} (h : -1 ≤ ρ) (h' : ρ ≤ 1) (x y : Cube n) :
    0 ≤ weight ρ x y := by
  apply Finset.prod_nonneg
  intro i _
  unfold bitWeight
  split <;> linarith

lemma noise_mem {ρ : ℝ} (h : -1 ≤ ρ) (h' : ρ ≤ 1)
    {f : Cube n → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : Cube n) :
    0 ≤ noise ρ f x ∧ noise ρ f x ≤ 1 := by
  refine ⟨Finset.sum_nonneg (fun y _ => mul_nonneg (weight_nonneg h h' x y) (hf y).1), ?_⟩
  calc
    noise ρ f x ≤ ∑ y, weight ρ x y := Finset.sum_le_sum fun y _ =>
      mul_le_of_le_one_right (weight_nonneg h h' x y) (hf y).2
    _ = 1 := weight_sum _ _

lemma Boolean.mem {f : Cube n → ℝ} (hf : Boolean f) (x : Cube n) :
    0 ≤ f x ∧ f x ≤ 1 := by
  rcases hf x with h | h <;> rw [h] <;> norm_num

lemma noise_zero (f : Cube n → ℝ) (x : Cube n) : noise 0 f x = avg f := by
  have hw (y : Cube n) : weight 0 x y = ((1:ℝ)/2)^n := by
    simp [weight, bitWeight]
  have hc := weight_sum 0 x
  simp only [hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hc
  unfold noise avg
  simp only [hw, ← Finset.mul_sum]
  rw [eq_div_iff (card_pos n).ne']
  calc
    _ = (↑(Fintype.card (Cube n)) * ((1:ℝ)/2)^n) * ∑ y, f y := by ring
    _ = _ := by rw [hc, one_mul]

lemma noise_one (f : Cube n → ℝ) (x : Cube n) : noise 1 f x = f x := by
  unfold noise
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
  · have hw : weight 1 x x = 1 := by
      unfold weight
      apply Finset.prod_eq_one
      intro i _
      norm_num [bitWeight]
    rw [hw, one_mul]
  · intro y _ hy
    have hne : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact hy (funext hn).symm
    obtain ⟨i, hi⟩ := hne
    have hw : weight 1 x y = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [bitWeight, hi]
    rw [hw, zero_mul]

lemma noise_compl (ρ : ℝ) (f : Cube n → ℝ) (x : Cube n) :
    noise ρ (fun y => 1 - f y) x = 1 - noise ρ f x := by
  simp only [noise, mul_sub, mul_one, Finset.sum_sub_distrib, weight_sum]

end NoiseStability
