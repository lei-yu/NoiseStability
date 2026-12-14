import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Real.Sqrt
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Order.MinMax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Std

/-!
# Noise Stability on the Hypercube: Order 1/2

Single-file edition for Lean 4.19 and Mathlib v4.19.0.
The full-dimensional results theorem1 and theorem2 require Remaining.
For the exact scope, search for "structure Remaining", "half_iff_tsallis",
"sharpness_rho", and "theorem corollary3". Only Mathlib and Std are
imported. Do not import this file together with the modular edition.
-/


/- Module Basic -/
section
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
end
end


/- Module Split -/
section
/-!
# The comparison with two mean-dependent corrections

Section 11 of *Noise Stability on the Hypercube: Order 1/2*.

The coefficients below need not be splines.  The main theorem, `strict_split`,
is a local induction step for arbitrary finite weighted ensembles. It takes the
quadratic comparison on the entire posterior square as an explicit hypothesis.
In particular this file does not certify the numerical search for feasible
weights. The pointwise identity and its normalization hold in the real numbers.
-/

noncomputable section
open scoped BigOperators

namespace NoiseStability.Split

structure Profiles where
  B : ℝ → ℝ
  A₁ : ℝ → ℝ
  A₂ : ℝ → ℝ
  k₁ : ℝ
  k₂ : ℝ

/-- The same split and weights are used at every point of the smaller cube. -/
structure Params where
  s : ℝ
  m : ℝ
  x : ℝ
  K : ℝ
  Q : ℝ

variable (d : Params) (P : Profiles)

def S (h : ℝ → ℝ) : ℝ := (h (d.m + d.x) + h (d.m - d.x)) / 2

def T (h : ℝ → ℝ) : ℝ := (h (d.m + d.x) - h (d.m - d.x)) / (2 * d.x)

def N (h : ℝ → ℝ) : ℝ := (h d.m - S d h) / d.x ^ 2

def gamma (h : ℝ → ℝ) : ℝ := N d h + d.K * S d h - 2 * d.s * d.Q * T d h

def ell (h : ℝ → ℝ) : ℝ := d.s * gamma d h

def coeff (h : ℝ → ℝ) : ℝ :=
  (1 - d.K * d.x ^ 2) / 2 * T d h + d.s * d.Q * S d h

def wp : ℝ := (1 - d.K * d.x ^ 2) / 2 + d.s * d.x * d.Q

def wm : ℝ := (1 - d.K * d.x ^ 2) / 2 - d.s * d.x * d.Q

theorem reconstruct (h : ℝ → ℝ) (hx : d.x ≠ 0) :
    h (d.m + d.x) = S d h + d.x * T d h ∧
    h (d.m - d.x) = S d h - d.x * T d h ∧
    h d.m = S d h + d.x ^ 2 * N d h := by
  unfold N T S
  constructor
  · field_simp [hx]; ring
  constructor <;> field_simp [hx] <;> ring

theorem weight_sum : wp d + wm d = 1 - d.K * d.x ^ 2 := by
  unfold wp wm
  ring

theorem weights_nonneg (hs : 0 < d.s) (hx : 0 < d.x)
    (hw : 2 * d.s * d.x * |d.Q| ≤ 1 - d.K * d.x ^ 2) :
    0 ≤ wp d ∧ 0 ≤ wm d := by
  have h : 0 ≤ 2 * d.s * d.x := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs d.Q) h
  have h₂ := mul_le_mul_of_nonneg_left (le_abs_self d.Q) h
  unfold wp wm
  constructor <;> linarith only [h₁, h₂, hw]

/-- The loss of total weight gives an exact positive surplus after translation. -/
theorem translated_profile (h : ℝ → ℝ) (δ : ℝ) (hx : d.x ≠ 0) :
    wp d * (h (d.m + d.x) - δ) + wm d * (h (d.m - d.x) - δ) +
      d.x ^ 2 * gamma d h =
    h d.m - δ + d.K * d.x ^ 2 * δ := by
  obtain ⟨h₁, h₂, h₃⟩ := reconstruct d h hx
  rw [h₁, h₂, h₃]
  unfold wp wm gamma
  ring

/-- The abstract averaged induction step. No assumption on the sign of Γ. -/
theorem strict_surplus (h : ℝ → ℝ) (δ yp ym y : ℝ)
    (hs : 0 < d.s) (hx : 0 < d.x) (hK : 0 < d.K) (hδ : 0 < δ)
    (hw : 2 * d.s * d.x * |d.Q| ≤ 1 - d.K * d.x ^ 2)
    (hp : d.s * (h (d.m + d.x) - δ) ≤ yp)
    (hm : d.s * (h (d.m - d.x) - δ) ≤ ym)
    (hparent : wp d * yp + wm d * ym + d.s * d.x ^ 2 * gamma d h ≤ y) :
    d.s * (h d.m - δ) < y := by
  obtain ⟨hpw, hmw⟩ := weights_nonneg d hs hx hw
  calc
    _ < d.s * (h d.m - δ + d.K * d.x ^ 2 * δ) := by
      apply mul_lt_mul_of_pos_left _ hs
      exact lt_add_of_pos_right _ (by positivity)
    _ = wp d * (d.s * (h (d.m + d.x) - δ)) +
        wm d * (d.s * (h (d.m - d.x) - δ)) + d.s * d.x ^ 2 * gamma d h := by
      rw [← translated_profile d h δ hx.ne']
      ring
    _ ≤ wp d * yp + wm d * ym + d.s * d.x ^ 2 * gamma d h :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hp hpw)
        (mul_le_mul_of_nonneg_left hm hmw)) (le_refl _)
    _ ≤ y := hparent

/-! ## Expansion of the pointwise residual, equation (69) -/

def g₀ (y : ℝ) : ℝ := y * (1 - y)

def g (k y : ℝ) : ℝ := y ^ 2 * (1 - y) / (1 - k * y)

def cost (m y : ℝ) : ℝ :=
  g₀ y + d.s * (P.A₁ m * g P.k₁ y + P.A₂ m * g P.k₂ y)

def bar (f : ℝ → ℝ) (a b : ℝ) : ℝ := (f a + f b) / 2

def diff (f : ℝ → ℝ) (a b : ℝ) : ℝ := f a - f b

def gain (f : ℝ → ℝ) (a b u w : ℝ) : ℝ := bar f u w - bar f a b

def residual (a b u w : ℝ) : ℝ :=
  bar (cost d P d.m) u w -
    wp d * cost d P (d.m + d.x) a - wm d * cost d P (d.m - d.x) b -
    d.s * d.x * gamma d P.B * ((a ^ 2 - b ^ 2) / 2)

def mixedGain (a b u w : ℝ) : ℝ :=
  gain g₀ a b u w +
  d.s * (P.A₁ d.m * gain (g P.k₁) a b u w + P.A₂ d.m * gain (g P.k₂) a b u w)

def meanPart (a b : ℝ) : ℝ :=
  d.K * bar g₀ a b + ell d P.A₁ * bar (g P.k₁) a b + ell d P.A₂ * bar (g P.k₂) a b

def skewPart (a b : ℝ) : ℝ :=
  d.Q * diff g₀ a b + coeff d P.A₁ * diff (g P.k₁) a b +
    coeff d P.A₂ * diff (g P.k₂) a b + gamma d P.B * ((a ^ 2 - b ^ 2) / 2)

private theorem component (h f : ℝ → ℝ) (a b : ℝ) (hx : d.x ≠ 0) :
    d.s * (h d.m * bar f a b - wp d * h (d.m + d.x) * f a -
      wm d * h (d.m - d.x) * f b) =
    d.x ^ 2 * ell d h * bar f a b - d.s * d.x * coeff d h * diff f a b := by
  obtain ⟨h₁, h₂, h₃⟩ := reconstruct d h hx
  rw [h₁, h₂, h₃]
  unfold bar diff wp wm ell gamma coeff
  ring

theorem pointwise_identity (a b u w : ℝ) (hx : d.x ≠ 0) :
    residual d P a b u w =
      mixedGain d P a b u w + d.x ^ 2 * meanPart d P a b - d.s * d.x * skewPart d P a b := by
  have h₁ := component d P.A₁ (g P.k₁) a b hx
  have h₂ := component d P.A₂ (g P.k₂) a b hx
  have h₀ : bar g₀ a b - wp d * g₀ a - wm d * g₀ b =
      d.x ^ 2 * d.K * bar g₀ a b - d.s * d.x * d.Q * diff g₀ a b := by
    unfold wp wm bar diff
    ring
  unfold residual mixedGain meanPart skewPart gain
  unfold bar diff at h₀ h₁ h₂ ⊢
  unfold cost
  linarith only [h₀, h₁, h₂]

/-! ## The rational corrections for a pair of inputs -/

def denom (k a b : ℝ) : ℝ := (1 - k * a) * (1 - k * b)

def newDen (k A U D : ℝ) : ℝ := D + 2 * k * U * (-1 + k * (A + U))

def kappa (k A U D : ℝ) : ℝ :=
  (1 - k) / k ^ 2 * (1 + (D + (2 - k * A) * (-1 + k * (A + U))) /
    (D * newDen k A U D))

def slope (k a b : ℝ) : ℝ :=
  a + b - (1 - k) * ((a + b) ^ 2 - a * b - k * a * b * (a + b)) / denom k a b

def leftCoeff (k a z : ℝ) : ℝ :=
  a / 2 * (1 / (1 - k * a) + z ^ 3 / (1 - k * (a * z)))

def rightCoeff (k a z : ℝ) : ℝ := (a * z) * z / (2 * (1 - k * (a * z)))

theorem g_partial_fractions (k y : ℝ) (hk : k ≠ 0) (hy : 1 - k * y ≠ 0) :
    g k y = y ^ 2 / k + (1 - k) / k ^ 2 * (y + 1 / k - 1 / (k * (1 - k * y))) := by
  unfold g
  field_simp [hk, hy]; ring

theorem g_diff (k a b : ℝ) (ha : 1 - k * a ≠ 0) (hb : 1 - k * b ≠ 0) :
    diff (g k) a b = (a - b) * slope k a b := by
  unfold diff g slope denom
  field_simp [ha, hb]; ring

theorem g_bar (k a z : ℝ) (ha : 1 - k * a ≠ 0) (hb : 1 - k * (a * z) ≠ 0) :
    bar (g k) a (a * z) = a * ((1 - a) * leftCoeff k a z + (1 - z) * rightCoeff k a z) := by
  unfold bar g leftCoeff rightCoeff
  field_simp [ha, hb]; ring

theorem g₀_diff (a b : ℝ) : diff g₀ a b = (a - b) * (1 - (a + b)) := by
  unfold diff g₀
  ring

theorem g₀_bar (a z : ℝ) :
    bar g₀ a (a * z) = a * ((1 - a) * ((1 + z ^ 2) / 2) + (1 - z) * (z / 2)) := by
  unfold bar g₀
  ring

theorem g₀_gain (a b u w : ℝ) (hsq : u ^ 2 + w ^ 2 = a ^ 2 + b ^ 2) :
    gain g₀ a b u w = (u + w - (a + b)) / 2 := by
  unfold gain bar g₀
  linarith only [hsq]

theorem product_difference (a b u w U : ℝ)
    (hsum : u + w = a + b + 2 * U) (hsq : u ^ 2 + w ^ 2 = a ^ 2 + b ^ 2) :
    u * w = a * b + 2 * U * (a + b + U) := by
  have h : (u + w) ^ 2 = (a + b + 2 * U) ^ 2 := by rw [hsum]
  linarith only [h, hsq]

theorem newDen_eq (k a b u w U : ℝ)
    (hsum : u + w = a + b + 2 * U) (hsq : u ^ 2 + w ^ 2 = a ^ 2 + b ^ 2) :
    denom k u w = newDen k (a + b) U (denom k a b) := by
  calc
    _ = 1 - k * (u + w) + k ^ 2 * (u * w) := by unfold denom; ring
    _ = _ := by
      rw [hsum, product_difference a b u w U hsum hsq]
      unfold newDen denom
      ring

private theorem g_pair_sum (k a b : ℝ) (hk : k ≠ 0)
    (ha : 1 - k * a ≠ 0) (hb : 1 - k * b ≠ 0) :
    bar (g k) a b = (a ^ 2 + b ^ 2) / (2 * k) +
      (1 - k) / k ^ 2 * ((a + b) / 2 + 1 / k - (2 - k * (a + b)) / (2 * k * denom k a b)) := by
  unfold bar
  rw [g_partial_fractions k a hk ha, g_partial_fractions k b hk hb]
  unfold denom
  field_simp [hk, ha, hb]; ring

private theorem kappa_factor (k A U D : ℝ) (hk : k ≠ 0) (hD : D ≠ 0)
    (hE : newDen k A U D ≠ 0) :
    (1 - k) / k ^ 2 * (U - ((2 - k * (A + 2 * U)) / (2 * k * newDen k A U D) -
      (2 - k * A) / (2 * k * D))) = U * kappa k A U D := by
  unfold kappa
  field_simp [hk, hD, hE]; unfold newDen; ring

theorem g_gain (k a b u w U : ℝ) (hk : k ≠ 0)
    (ha : 1 - k * a ≠ 0) (hb : 1 - k * b ≠ 0)
    (hu : 1 - k * u ≠ 0) (hw : 1 - k * w ≠ 0)
    (hsum : u + w = a + b + 2 * U) (hsq : u ^ 2 + w ^ 2 = a ^ 2 + b ^ 2) :
    gain (g k) a b u w = U * kappa k (a + b) U (denom k a b) := by
  have hD : denom k a b ≠ 0 := mul_ne_zero ha hb
  have hE : newDen k (a + b) U (denom k a b) ≠ 0 := by
    rw [← newDen_eq k a b u w U hsum hsq]
    exact mul_ne_zero hu hw
  unfold gain
  rw [g_pair_sum k u w hk hu hw, g_pair_sum k a b hk ha hb, hsq, hsum,
    newDen_eq k a b u w U hsum hsq, ← kappa_factor k (a + b) U (denom k a b) hk hD hE]
  ring

/-! ## Rationalization of the mixed roots -/

def mix (p a b : ℝ) : ℝ := Real.sqrt ((1 - p) * a ^ 2 + p * b ^ 2)

def r (s z : ℝ) : ℝ := Real.sqrt (z ^ 2 + s ^ 2 * (1 - z ^ 2) ^ 2 / 4)

def rootSum (s z : ℝ) : ℝ := Real.sqrt (1 + z ^ 2 + 2 * r s z)

def nu (s z : ℝ) : ℝ := (1 + z) ^ 2 / (4 * (r s z + z) * (rootSum s z + 1 + z))

def U (s a z : ℝ) : ℝ := a * s ^ 2 * (1 - z) ^ 2 * nu s z

theorem mix_sq (p a b : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    mix p a b ^ 2 = (1 - p) * a ^ 2 + p * b ^ 2 := by
  unfold mix
  apply Real.sq_sqrt
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg _))
    (mul_nonneg hp (sq_nonneg _))

theorem mix_sq_sum (p a b : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    mix p a b ^ 2 + mix p b a ^ 2 = a ^ 2 + b ^ 2 := by
  rw [mix_sq p a b hp hq, mix_sq p b a hp hq]
  ring

theorem mix_le_one (p a b : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    mix p a b ≤ 1 := by
  have ha₂ : a ^ 2 ≤ 1 := by nlinarith only [ha, ha']
  have hb₂ : b ^ 2 ≤ 1 := by nlinarith only [hb, hb']
  have h₁ := mul_le_mul_of_nonneg_left ha₂ (sub_nonneg.mpr hq)
  have h₂ := mul_le_mul_of_nonneg_left hb₂ hp
  nlinarith only [mix_sq p a b hp hq, h₁, h₂]

theorem r_sq (s z : ℝ) :
    r s z ^ 2 = z ^ 2 + s ^ 2 * (1 - z ^ 2) ^ 2 / 4 := by
  unfold r
  exact Real.sq_sqrt (by positivity)

theorem r_pos (s z : ℝ) (hs : 0 < s) (hz : 0 ≤ z) : 0 < r s z := by
  unfold r
  apply Real.sqrt_pos.2
  rcases hz.eq_or_lt with hz0 | hz'
  · rw [← hz0]
    have h : 0 < s ^ 2 := by positivity
    linarith only [h]
  · positivity

theorem rootSum_sq (s z : ℝ) :
    rootSum s z ^ 2 = 1 + z ^ 2 + 2 * r s z := by
  unfold rootSum
  have hr : 0 ≤ r s z := Real.sqrt_nonneg _
  exact Real.sq_sqrt (by positivity)

private theorem eq_of_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by
  simpa only [Real.sqrt_sq ha, Real.sqrt_sq hb] using congrArg Real.sqrt h

theorem mix_prod (p s a z : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (hsp : s ^ 2 = 4 * p * (1 - p)) :
    mix p a (a*z) * mix p (a*z) a = a ^ 2 * r s z := by
  refine eq_of_sq (a := mix p a (a*z) * mix p (a*z) a) (b := a ^ 2 * r s z) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) ?_
  rw [mul_pow, mix_sq p a (a*z) hp hq, mix_sq p (a*z) a hp hq,
    mul_pow (a ^ 2) (r s z), r_sq, hsp]
  ring

theorem mix_sum (p s a z : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (ha : 0 ≤ a)
    (hsp : s ^ 2 = 4 * p * (1 - p)) :
    mix p a (a*z) + mix p (a*z) a = a * rootSum s z := by
  refine eq_of_sq (a := mix p a (a*z) + mix p (a*z) a) (b := a * rootSum s z) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg ha (Real.sqrt_nonneg _)) ?_
  calc
    _ = mix p a (a*z) ^ 2 + mix p (a*z) a ^ 2 +
        2 * (mix p a (a*z) * mix p (a*z) a) := by ring
    _ = _ := by
      rw [mix_sq_sum p a (a*z) hp hq, mix_prod p s a z hp hq hsp,
        mul_pow a (rootSum s z), rootSum_sq]
      ring

theorem rationalize (s z : ℝ) (hs : 0 < s) (hz : 0 ≤ z) :
    rootSum s z - (1 + z) = 2 * s ^ 2 * (1 - z) ^ 2 * nu s z := by
  have hr := r_pos s z hs hz
  have hA : 0 ≤ rootSum s z := Real.sqrt_nonneg _
  have h₁ : r s z + z ≠ 0 := by positivity
  have h₂ : rootSum s z + 1 + z ≠ 0 := by positivity
  have h₃ : (rootSum s z - (1 + z)) * (rootSum s z + 1 + z) = 2 * (r s z - z) := by
    linarith only [rootSum_sq s z]
  have h₄ : (r s z - z) * (r s z + z) = s ^ 2 * (1 - z ^ 2) ^ 2 / 4 := by
    linarith only [r_sq s z]
  calc
    _ = 2 * (r s z - z) / (rootSum s z + 1 + z) := (eq_div_iff h₂).2 h₃
    _ = _ := by
      have h₅ := (eq_div_iff h₁).2 h₄
      rw [h₅]
      unfold nu
      field_simp [h₁, h₂]; ring

theorem mix_shift (p s a z : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (ha : 0 ≤ a) (hz : 0 ≤ z) (hs : 0 < s) (hsp : s ^ 2 = 4 * p * (1 - p)) :
    mix p a (a*z) + mix p (a*z) a = a + a*z + 2 * U s a z := by
  rw [mix_sum p s a z hp hq ha hsp]
  unfold U
  linarith only [congrArg (fun t : ℝ => a * t) (rationalize s z hs hz)]

/-! ## Normalization, equation (70) -/

def L (a z : ℝ) : ℝ :=
  d.K * ((1 + z ^ 2) / 2) + ell d P.A₁ * leftCoeff P.k₁ a z +
    ell d P.A₂ * leftCoeff P.k₂ a z

def M (a z : ℝ) : ℝ :=
  d.K * (z / 2) + ell d P.A₁ * rightCoeff P.k₁ a z +
    ell d P.A₂ * rightCoeff P.k₂ a z

def R₀ (a z : ℝ) : ℝ :=
  -(d.Q * (1 - (a + a*z)) + coeff d P.A₁ * slope P.k₁ a (a*z) +
    coeff d P.A₂ * slope P.k₂ a (a*z)) - gamma d P.B * (a + a*z) / 2

def D (a z : ℝ) : ℝ :=
  nu d.s z * (1 + d.s * (
    P.A₁ d.m * kappa P.k₁ (a + a*z) (U d.s a z) (denom P.k₁ a (a*z)) +
    P.A₂ d.m * kappa P.k₂ (a + a*z) (U d.s a z) (denom P.k₂ a (a*z))))

def xi (z : ℝ) : ℝ := (1 - z) / (d.x / d.s)

def R (a z : ℝ) : ℝ := d.x / d.s * M d P a z + R₀ d P a z

def quadratic (a z : ℝ) : ℝ :=
  (1 - a) * L d P a z + xi d z * R d P a z + xi d z ^ 2 * D d P a z

theorem quadratic_eq (a z : ℝ) (hs : 0 < d.s) (hx : 0 < d.x) :
    quadratic d P a z = (1 - a) * L d P a z + (1 - z) * M d P a z +
      xi d z * R₀ d P a z + xi d z ^ 2 * D d P a z := by
  unfold quadratic R xi
  field_simp [hs.ne', hx.ne']; ring

def Admissible (k : ℝ) : Prop := 0 < k ∧ k < 1

private theorem denominator_ne {k t : ℝ} (hk : Admissible k) (ht : t ≤ 1) :
    1 - k * t ≠ 0 := by
  have h := mul_le_mul_of_nonneg_left ht hk.1.le
  linarith only [hk.2, h]

private theorem mean_normalized (a z : ℝ) (ha : a ≤ 1) (hb : a*z ≤ 1)
    (h₁ : Admissible P.k₁) (h₂ : Admissible P.k₂) :
    meanPart d P a (a*z) = a * ((1 - a) * L d P a z + (1 - z) * M d P a z) := by
  unfold meanPart L M
  rw [g₀_bar, g_bar P.k₁ a z (denominator_ne h₁ ha) (denominator_ne h₁ hb),
    g_bar P.k₂ a z (denominator_ne h₂ ha) (denominator_ne h₂ hb)]
  ring

private theorem skew_normalized (a z : ℝ) (ha : a ≤ 1) (hb : a*z ≤ 1)
    (h₁ : Admissible P.k₁) (h₂ : Admissible P.k₂) :
    skewPart d P a (a*z) = -(a * (1 - z)) * R₀ d P a z := by
  unfold skewPart R₀
  rw [g₀_diff, g_diff P.k₁ a (a*z) (denominator_ne h₁ ha) (denominator_ne h₁ hb),
    g_diff P.k₂ a (a*z) (denominator_ne h₂ ha) (denominator_ne h₂ hb)]
  ring

private theorem gain_normalized (a z u w : ℝ)
    (ha : a ≤ 1) (hb : a*z ≤ 1) (hu : u ≤ 1) (hw : w ≤ 1)
    (h₁ : Admissible P.k₁) (h₂ : Admissible P.k₂)
    (hsum : u + w = a + a*z + 2 * U d.s a z)
    (hsq : u ^ 2 + w ^ 2 = a ^ 2 + (a*z) ^ 2) :
    mixedGain d P a (a*z) u w = a * d.s ^ 2 * (1 - z) ^ 2 * D d P a z := by
  have gc (k : ℝ) (hk : Admissible k) :=
    g_gain k a (a*z) u w (U d.s a z) hk.1.ne' (denominator_ne hk ha)
      (denominator_ne hk hb) (denominator_ne hk hu) (denominator_ne hk hw) hsum hsq
  unfold mixedGain D
  rw [g₀_gain a (a*z) u w hsq, hsum, gc P.k₁ h₁, gc P.k₂ h₂]
  unfold U
  ring

/-- Identity prior to division by the possibly vanishing factor a x². -/
theorem normalization (p a z : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (ha₀ : 0 ≤ a) (ha : a ≤ 1) (hz₀ : 0 ≤ z) (hz : z ≤ 1)
    (hs : 0 < d.s) (hx : 0 < d.x) (hsp : d.s ^ 2 = 4 * p * (1 - p))
    (h₁ : Admissible P.k₁) (h₂ : Admissible P.k₂) :
    residual d P a (a*z) (mix p a (a*z)) (mix p (a*z) a) =
      a * d.x ^ 2 * quadratic d P a z := by
  have hb₀ := mul_nonneg ha₀ hz₀
  have hb : a*z ≤ 1 := (mul_le_mul_of_nonneg_left hz ha₀).trans (by simpa only [mul_one] using ha)
  have hu := mix_le_one p a (a*z) hp hq ha₀ ha hb₀ hb
  have hw := mix_le_one p (a*z) a hp hq hb₀ hb ha₀ ha
  have hsum := mix_shift p d.s a z hp hq ha₀ hz₀ hs hsp
  have hsq := mix_sq_sum p a (a*z) hp hq
  rw [pointwise_identity d P _ _ _ _ hx.ne', mean_normalized d P a z ha hb h₁ h₂,
    skew_normalized d P a z ha hb h₁ h₂, gain_normalized d P a z _ _ ha hb hu hw h₁ h₂ hsum hsq,
    quadratic_eq d P a z hs hx]
  unfold xi
  field_simp [hs.ne', hx.ne']; ring

/-! ## Passing from the unit square to a split of finite ensembles -/

/-- The square in Lemma 11. The same d, including K and Q, is used for all a,z. -/
def WholeSquare : Prop :=
  ∀ a z : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ z → z ≤ 1 → 0 ≤ quadratic d P a z

private theorem ratio_exists (a b : ℝ) (hb : 0 ≤ b) (hba : b ≤ a) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ a * z = b := by
  rcases (hb.trans hba).eq_or_lt with h | h
  · exact ⟨0, le_refl _, zero_le_one, by rw [mul_zero]; exact le_antisymm hb (hba.trans h.ge)⟩
  · refine ⟨b / a, div_nonneg hb h.le, (div_le_iff₀ h).2 ?_, ?_⟩
    · simpa only [one_mul] using hba
    · field_simp [h.ne']

theorem pointwise_nonneg (p a b : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1)
    (hs : 0 < d.s) (hx : 0 < d.x) (hsp : d.s ^ 2 = 4 * p * (1 - p))
    (h₁ : Admissible P.k₁) (h₂ : Admissible P.k₂) (hall : WholeSquare d P) :
    0 ≤ residual d P a b (mix p a b) (mix p b a) := by
  have ha₀ := hb.trans hba
  obtain ⟨z, hz₀, hz, heq⟩ := ratio_exists a b hb hba
  rw [← heq, normalization d P p a z hp hq ha₀ ha hz₀ hz hs hx hsp h₁ h₂]
  exact mul_nonneg (mul_nonneg ha₀ (sq_nonneg _)) (hall a z ha₀ ha hz₀ hz)

variable {ι : Type*}

/-- A finite weighted sum. No normalization is needed for the local argument. -/
def avg (I : Finset ι) (μ f : ι → ℝ) : ℝ := ∑ i ∈ I, μ i * f i

def parent (p a b : ℝ) : ℝ := bar (cost d P d.m) (mix p a b) (mix p b a)

private theorem integrate_residual (I : Finset ι) (μ a b : ι → ℝ) (p : ℝ) :
    avg I μ (fun i => residual d P (a i) (b i) (mix p (a i) (b i)) (mix p (b i) (a i))) =
    avg I μ (fun i => parent d P p (a i) (b i)) -
      wp d * avg I μ (fun i => cost d P (d.m + d.x) (a i)) -
      wm d * avg I μ (fun i => cost d P (d.m - d.x) (b i)) -
      (d.s * d.x * gamma d P.B / 2) * avg I μ (fun i => a i ^ 2 - b i ^ 2) := by
  unfold avg
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold parent residual
  ring

/-- The strict induction step of Section 11. The two child estimates can be
nonstrict. The only universal numerical input is the comparison on the square. -/
theorem strict_split (I : Finset ι) (μ a b : ι → ℝ) (p δ : ℝ)
    (hμ : ∀ i ∈ I, 0 ≤ μ i)
    (hrange : ∀ i ∈ I, 0 ≤ b i ∧ b i ≤ a i ∧ a i ≤ 1)
    (hp : 0 ≤ p) (hq : p ≤ 1) (hs : 0 < d.s) (hx : 0 < d.x)
    (hsp : d.s ^ 2 = 4 * p * (1 - p)) (hK : 0 < d.K) (hδ : 0 < δ)
    (hw : 2 * d.s * d.x * |d.Q| ≤ 1 - d.K * d.x ^ 2)
    (h₁ : Admissible P.k₁) (h₂ : Admissible P.k₂) (hall : WholeSquare d P)
    (hmean : avg I μ (fun i => a i ^ 2 - b i ^ 2) = 2 * d.x)
    (hplus : d.s * (P.B (d.m + d.x) - δ) ≤
      avg I μ (fun i => cost d P (d.m + d.x) (a i)))
    (hminus : d.s * (P.B (d.m - d.x) - δ) ≤
      avg I μ (fun i => cost d P (d.m - d.x) (b i))) :
    d.s * (P.B d.m - δ) < avg I μ (fun i => parent d P p (a i) (b i)) := by
  have hr : 0 ≤ avg I μ (fun i =>
      residual d P (a i) (b i) (mix p (a i) (b i)) (mix p (b i) (a i))) := by
    apply Finset.sum_nonneg
    intro i hi
    obtain ⟨hb, hba, ha⟩ := hrange i hi
    exact mul_nonneg (hμ i hi) (pointwise_nonneg d P p (a i) (b i) hp hq hb hba ha
      hs hx hsp h₁ h₂ hall)
  rw [integrate_residual d P I μ a b p, hmean] at hr
  apply strict_surplus d P.B δ _ _ _ hs hx hK hδ hw hplus hminus
  linarith only [hr]

/-- The end intervals use affine interpolation instead of the split certificate. -/
theorem strict_affine (δ yp ym y : ℝ)
    (haff : P.B (d.m + d.x) + P.B (d.m - d.x) = 2 * P.B d.m)
    (hp : d.s * (P.B (d.m + d.x) - δ) ≤ yp)
    (hm : d.s * (P.B (d.m - d.x) - δ) ≤ ym)
    (hc : (yp + ym) / 2 < y) :
    d.s * (P.B d.m - δ) < y := by
  linarith only [hp, hm, hc, congrArg (fun t : ℝ => d.s * t) haff]

/-! ## At balance the two correction terms disappear -/

def center (s : ℝ) : ℝ := 1 / (2 * (1 + Real.sqrt (1 + s)))

theorem center_eq (s : ℝ) (hs : 0 ≤ s) :
    1 / 2 + s * center s = Real.sqrt (1 + s) / 2 := by
  have hr : 0 < 1 + Real.sqrt (1 + s) := by positivity
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + s by positivity)
  unfold center
  field_simp [hr.ne']; linarith only [hsq]

theorem balanced_cost (y : ℝ) (h₁ : P.A₁ (1 / 2) = 0) (h₂ : P.A₂ (1 / 2) = 0) :
    cost d P (1 / 2) y = y - y ^ 2 := by
  unfold cost g₀
  rw [h₁, h₂]
  ring

/-- The corrected profile at balance gives the exact half-order benchmark. -/
theorem center_transfer (I : Finset ι) (μ y : ι → ℝ)
    (hs : 0 ≤ d.s) (h₁ : P.A₁ (1 / 2) = 0) (h₂ : P.A₂ (1 / 2) = 0)
    (hy : avg I μ (fun i => y i ^ 2) = 1 / 2) :
    avg I μ (fun i => cost d P (1 / 2) (y i)) -
      d.s * (P.B (1 / 2) - (P.B (1 / 2) - center d.s)) =
    avg I μ y - Real.sqrt (1 + d.s) / 2 := by
  have he : avg I μ (fun i => cost d P (1 / 2) (y i)) =
      avg I μ y - avg I μ (fun i => y i ^ 2) := by
    unfold avg
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [balanced_cost d P (y i) h₁ h₂]
    ring
  rw [he, hy]
  linarith only [center_eq d.s hs]

/-! ## Divided differences at a cubic knot, Appendix A -/

/-- A cubic written in the centered basis of the parent interval. -/
def cubic (c₀ c₁ c₂ c₃ t : ℝ) : ℝ :=
  c₀ + c₁ * (t-d.m) + c₂ * (t-d.m)^2 + c₃ * (t-d.m)^3

theorem cubic_differences (c₀ c₁ c₂ c₃ : ℝ) (hx : d.x ≠ 0) :
    T d (cubic d c₀ c₁ c₂ c₃) = c₁ + d.x ^ 2 * c₃ ∧
    N d (cubic d c₀ c₁ c₂ c₃) = -c₂ := by
  unfold T N S cubic
  constructor <;> field_simp [hx] <;> ring

/-- Perspective of the positive-part cube, divided by two.
This form also assigns its continuous value at zero split width. -/
def W (x b : ℝ) : ℝ := x / 2 * max (1 - b / x) 0 ^ 3

theorem W_scaled (x b : ℝ) (hx : 0 < x) :
    (max (x-b) 0)^3 = 2 * x^2 * W x b := by
  unfold W
  rcases le_total b x with h | h
  · rw [max_eq_left (sub_nonneg.mpr h),
      max_eq_left (sub_nonneg.mpr ((div_le_iff₀ hx).2 (by simpa using h)))]
    field_simp [hx.ne']; ring
  · rw [max_eq_right (sub_nonpos.mpr h),
      max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hx).2 (by simpa using h)))]
    ring

/-- A knot to the right affects only the upper child. -/
theorem right_knot (h : ℝ → ℝ) (b c : ℝ) (hx : 0 < d.x) (hb : d.m ≤ b) :
    let g := fun t => h t + c * max (t-b) 0 ^ 3
    T d g = T d h + c * d.x * W d.x (b-d.m) ∧
    N d g = N d h - c * W d.x (b-d.m) := by
  dsimp only
  unfold T N S
  dsimp only
  rw [show d.m + d.x - b = d.x - (b - d.m) by ring,
    W_scaled _ _ hx, max_eq_right (show d.m - d.x - b ≤ 0 by linarith),
    max_eq_right (sub_nonpos.mpr hb)]
  constructor <;> field_simp [hx.ne'] <;> ring

/-- A knot to the left affects only the lower child. -/
theorem left_knot (h : ℝ → ℝ) (b c : ℝ) (hx : 0 < d.x) (hb : b ≤ d.m) :
    let g := fun t => h t + c * max (b-t) 0 ^ 3
    T d g = T d h - c * d.x * W d.x (d.m-b) ∧
    N d g = N d h - c * W d.x (d.m-b) := by
  dsimp only
  unfold T N S
  dsimp only
  rw [show b - (d.m - d.x) = d.x - (d.m - b) by ring,
    W_scaled _ _ hx, max_eq_right (show b - (d.m + d.x) ≤ 0 by linarith),
    max_eq_right (sub_nonpos.mpr hb)]
  constructor <;> field_simp [hx.ne'] <;> ring

def plane (u x b : ℝ) : ℝ := (1+2*u)*(1-u)^2*x - 3*(1-u)^2*b

theorem plane_le (u x b : ℝ) (hu : u ≤ 1) (hx : 0 ≤ x) (hb : 0 ≤ b) :
    plane u x b ≤ 2 * W x b := by
  unfold plane W
  rcases le_total x b with h | h
  · have he : (1+2*u)*x ≤ 3*b := by
      linarith only [h, mul_le_mul_of_nonneg_right hu hx]
    have hl := mul_le_mul_of_nonneg_left he (sq_nonneg (1-u))
    have hn : 0 ≤ x/2 * max (1-b/x) 0 ^ 3 := by positivity
    linarith only [hl,hn]
  · rcases hx.eq_or_lt with hzero | hp
    · have he : b = 0 := by linarith
      simp [← hzero, he]
    have hv : b/x ≤ 1 := (div_le_iff₀ hp).2 (by simpa using h)
    rw [max_eq_left (sub_nonneg.mpr hv)]
    have ht : 0 ≤ x * ((b/x-u)^2 * (3-b/x-2*u)) :=
      mul_nonneg hx (mul_nonneg (sq_nonneg _) (by linarith))
    have hbx : b = x * (b/x) := by field_simp [hp.ne']
    have hc : 3 * (1-u)^2 * b = 3 * (1-u)^2 * (x * (b/x)) := by rw [← hbx]
    linarith only [ht,hc]

theorem touching_plane (x b : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ b) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ plane u x b = 2 * W x b := by
  rcases hx.eq_or_lt with hzero | hp
  · exact ⟨1,zero_le_one,le_rfl,by simp [plane,W,← hzero]⟩
  rcases le_total (b/x) 1 with h | h
  · refine ⟨b/x,div_nonneg hb hx,h,?_⟩
    unfold plane W
    rw [max_eq_left (sub_nonneg.mpr h)]
    field_simp [hp.ne']; ring
  · refine ⟨1,zero_le_one,le_rfl,?_⟩
    unfold plane W
    rw [max_eq_right (sub_nonpos.mpr h)]
    ring

/-- Convexity on the closed nonnegative quadrant. The argument includes x = 0. -/
theorem W_convex (x₀ b₀ x₁ b₁ t : ℝ) (hx₀ : 0 ≤ x₀) (hb₀ : 0 ≤ b₀)
    (hx₁ : 0 ≤ x₁) (hb₁ : 0 ≤ b₁) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    W ((1-t)*x₀+t*x₁) ((1-t)*b₀+t*b₁) ≤ (1-t)*W x₀ b₀ + t*W x₁ b₁ := by
  have h : 0 ≤ 1-t := sub_nonneg.mpr ht'
  obtain ⟨u,_,hu,he⟩ := touching_plane ((1-t)*x₀+t*x₁) ((1-t)*b₀+t*b₁)
    (by positivity) (by positivity)
  have h₀ := mul_le_mul_of_nonneg_left (plane_le u x₀ b₀ hu hx₀ hb₀) h
  have h₁ := mul_le_mul_of_nonneg_left (plane_le u x₁ b₁ hu hx₁ hb₁) ht
  unfold plane at he h₀ h₁
  linarith only [he,h₀,h₁]

/-! ## The quadratic tests in Appendix A -/

theorem nu_lower (s z : ℝ) (hs : 0 < s) (hs' : s ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    1/8 ≤ nu s z := by
  have hr := r_pos s z hs hz
  have hv : 0 ≤ rootSum s z := Real.sqrt_nonneg _
  have hs₂ : s^2 ≤ 1 := by nlinarith
  have hz₂ : z^2 ≤ 1 := by nlinarith
  have hr' : r s z ≤ (1+z^2)/2 := by
    have h : s^2 * (1-z^2)^2 ≤ 1 * (1-z^2)^2 :=
      mul_le_mul_of_nonneg_right hs₂ (sq_nonneg _)
    unfold r
    rw [Real.sqrt_le_left (by positivity)]
    linarith only [h]
  have hv' : rootSum s z ≤ 2 := by
    unfold rootSum
    rw [Real.sqrt_le_left (by norm_num)]
    linarith only [hr',hz₂]
  have h₁ := mul_le_mul_of_nonneg_left (show rootSum s z + 1 + z ≤ 4 by linarith)
    (show 0 ≤ 4 * (r s z + z) by positivity)
  unfold nu
  rw [le_div_iff₀ (by positivity)]
  linarith only [hr',h₁]

/-- The third test in Appendix A removes the division by the split width. -/
theorem scaled_quadratic (a z : ℝ) (hs : 0 < d.s) (hx : 0 < d.x) :
    (d.x/d.s)^2 * quadratic d P a z =
      (d.x/d.s)^2 * (1-a) * L d P a z +
      (1-z) * (d.x/d.s * R d P a z + (1-z) * D d P a z) := by
  unfold quadratic xi
  field_simp [hx.ne',hs.ne']; ring

/-- Completing the square with a uniform lower curvature bound. -/
theorem quadratic_test (A E D t ξ Z c : ℝ)
    (hc : 0 < c) (hD : c ≤ D) (hZ : Z ≤ A + t * E + t ^ 2 * D)
    (hdisc : (E + 2 * t * D) ^ 2 < 4 * Z * c) :
    0 < A + ξ * E + ξ ^ 2 * D := by
  have haux : 0 < Z + (ξ - t) * (E + 2 * t * D) + (ξ - t) ^ 2 * c := by
    apply pos_of_mul_pos_right _ (show 0 ≤ 4 * c by positivity)
    linarith only [hdisc, sq_nonneg (2 * c * (ξ - t) + E + 2 * t * D)]
  have hmul := mul_le_mul_of_nonneg_left hD (sq_nonneg (ξ - t))
  linarith only [hZ, hmul, haux]

/-- A nonnegative inward derivative at the left endpoint needs no discriminant test. -/
theorem quadratic_left (A E D t ξ : ℝ) (hD : 0 ≤ D)
    (ht : t ≤ ξ) (hder : 0 ≤ E + 2 * t * D) (hv : 0 ≤ A + t * E + t ^ 2 * D) :
    0 ≤ A + ξ * E + ξ ^ 2 * D := by
  linarith only [hv, mul_nonneg (sub_nonneg.mpr ht) hder, mul_nonneg (sq_nonneg (ξ - t)) hD]

theorem quadratic_right (A E D t ξ : ℝ) (hD : 0 ≤ D)
    (ht : ξ ≤ t) (hder : E + 2 * t * D ≤ 0) (hv : 0 ≤ A + t * E + t ^ 2 * D) :
    0 ≤ A + ξ * E + ξ ^ 2 * D := by
  linarith only [hv, mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht) hder,
    mul_nonneg (sq_nonneg (ξ - t)) hD]

/-- Only the adverse side of the derivative enclosure is required. -/
theorem quadratic_sided (A E D t ξ Z c H : ℝ)
    (hc : 0 < c) (hD : c ≤ D) (hZ : Z ≤ A + t * E + t ^ 2 * D)
    (hl : ξ < t → E + 2 * t * D ≤ H) (hr : t < ξ → -H ≤ E + 2 * t * D)
    (hdisc : H^2 < 4 * Z * c) : 0 < A + ξ * E + ξ ^ 2 * D := by
  have hpos : 0 < 4 * c := by positivity
  have hd := mul_le_mul_of_nonneg_left hD (sq_nonneg (ξ-t))
  have hq : 0 < Z + (ξ-t) * (E + 2*t*D) + (ξ-t)^2*c := by
    rcases lt_trichotomy ξ t with h | h | h
    · have hm := mul_le_mul_of_nonpos_left (hl h) (sub_nonpos.mpr h.le)
      have hv : 0 < Z + (ξ-t)*H + (ξ-t)^2*c := by
        apply pos_of_mul_pos_right _ hpos.le
        linarith only [hdisc,sq_nonneg (2*c*(ξ-t) + H)]
      linarith only [hv,hm]
    · rw [h, sub_self, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, add_zero]
      apply pos_of_mul_pos_right _ hpos.le
      linarith only [hdisc,sq_nonneg H]
    · have hm := mul_le_mul_of_nonneg_left (hr h) (sub_nonneg.mpr h.le)
      have hv : 0 < Z - (ξ-t)*H + (ξ-t)^2*c := by
        apply pos_of_mul_pos_right _ hpos.le
        linarith only [hdisc,sq_nonneg (2*c*(ξ-t) - H)]
      linarith only [hv,hm]
  linarith only [hZ,hq,hd]

/-- Retain the affine dependence on the posterior amplitude in the lower
bound. Verification at its two endpoints implies verification throughout. -/
theorem quadratic_affine (a₀ a₁ a t ξ L E D l e r c : ℝ)
    (ha : a = (1-t)*a₀ + t*a₁) (ha' : a ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hξ : 0 ≤ ξ) (hL : l ≤ L) (hE : e + a*r ≤ E) (hD : c ≤ D)
    (h₀ : 0 ≤ (1-a₀)*l + ξ*(e+a₀*r) + ξ^2*c)
    (h₁ : 0 ≤ (1-a₁)*l + ξ*(e+a₁*r) + ξ^2*c) :
    0 ≤ (1-a)*L + ξ*E + ξ^2*D := by
  have h : 0 ≤ (1-a)*l + ξ*(e+a*r) + ξ^2*c := by
    rw [ha]
    linarith only [mul_nonneg (sub_nonneg.mpr ht') h₀,mul_nonneg ht h₁]
  exact h.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr ha'))
    (mul_le_mul_of_nonneg_left hE hξ)) (mul_le_mul_of_nonneg_left hD (sq_nonneg ξ)))

/-- The finite cutoff of the first family is safe once its stated
coefficient bounds have been verified. -/
theorem beyond_cutoff (A E D ξ : ℝ) (hD : 108/8000 ≤ D) (hE : -(10^50) ≤ E)
    (hξ : 10^60 ≤ ξ) (hv : 0 ≤ A + 10^60 * E + (10^60)^2 * D) :
    0 ≤ A + ξ * E + ξ ^ 2 * D := by
  apply quadratic_left A E D (10^60) ξ (by linarith) hξ _ hv
  linarith only [hD,hE]

end NoiseStability.Split
end
end


/- Module Data -/
section
/-!
# Exact profile controls for Section 11
Generated by `scripts/extract_splines.py`. Each row is one control triple
for B, A₁, A₂, in units of 10⁻¹¹. Parameter labels are in units of 10⁻³
for k and 10⁻⁵ for g. No floating-point conversions are used.
-/
namespace NoiseStability.Certificates

structure Row where
  b : Int
  a₁ : Int
  a₂ : Int
  deriving Inhabited, Repr

structure Table where
  label : Int
  rows : List Row
  deriving Inhabited, Repr

/-- k70.txt -/
def k70 : Table := ⟨70, [
  ⟨0, -18844676971, -9785258833⟩,
  ⟨283633309, -18844676971, -9785258833⟩,
  ⟨850899927, -18844676971, -9785258833⟩,
  ⟨1985433163, -18844676971, -9785258833⟩,
  ⟨3751203328, -11976414873, -8320677344⟩,
  ⟨5464677762, -11681087701, -7602919436⟩,
  ⟨8533268102, -8373489950, -6124122378⟩,
  ⟨12003679163, -7190500143, -5156828834⟩,
  ⟨15699701609, -5602476876, -4173353305⟩,
  ⟨18615566562, -4570324607, -3375569432⟩,
  ⟨20888880781, -3569731909, -2712376290⟩,
  ⟨22601245787, -2746072986, -2114167681⟩,
  ⟨23805326994, -1940945197, -1568799592⟩,
  ⟨24536052850, -1309783843, -1024921568⟩,
  ⟨24816286326, -660018309, -502385154⟩,
  ⟨24658893601, -6238306, 1955451⟩,
  ⟨24068721177, 684971533, 494563350⟩,
  ⟨23041227295, 1029859594, 1058391111⟩,
  ⟨21571874869, 1233209000, 1568220838⟩,
  ⟨19661659655, 149212606, 2324880810⟩,
  ⟨17312321235, -1795967576, 3160894011⟩,
  ⟨14526405739, -4883550497, 4126288671⟩,
  ⟨12079492234, -3046393786, 10016422965⟩,
  ⟨8988202513, -893890786, 10835810931⟩,
  ⟨6153021171, 9562525844, 12651151588⟩,
  ⟨3881905462, 28432752303, 14679544534⟩,
  ⟨2635889974, 34733511166, 15563898592⟩,
  ⟨1426979785, 53664273012, 15588313314⟩,
  ⟨611562765, 53664273012, 15588313314⟩,
  ⟨203854255, 53664273012, 15588313314⟩,
  ⟨0, 53664273012, 15588313314⟩
]⟩

/-- k80.txt -/
def k80 : Table := ⟨80, [
  ⟨0, -20540764803, -9303539906⟩,
  ⟨286679493, -20540764803, -9303539906⟩,
  ⟨860038479, -20540764803, -9303539906⟩,
  ⟨2006756451, -20540764803, -9303539906⟩,
  ⟨3791674299, -12581870424, -8276215095⟩,
  ⟨5518276727, -12320171229, -7459902694⟩,
  ⟨8605388868, -8588270754, -6180528198⟩,
  ⟨12085642509, -7398481687, -5167820746⟩,
  ⟨15781875525, -5814403426, -4176117889⟩,
  ⟨18689737718, -4644367011, -3384600582⟩,
  ⟨20949566451, -3683874359, -2712546903⟩,
  ⟨22645250287, -2842975250, -2112439230⟩,
  ⟨23831935342, -2034784774, -1557786588⟩,
  ⟨24544506066, -1330942935, -1022613966⟩,
  ⟨24806956144, -635396361, -508444031⟩,
  ⟨24632477349, -3983440, 841886⟩,
  ⟨24027451390, 651330121, 505076487⟩,
  ⟨22987850761, 1054048221, 1050650822⟩,
  ⟨21510168755, 1264094450, 1546930200⟩,
  ⟨19599664126, 203079589, 2275224791⟩,
  ⟨17256125118, -1695689115, 3133040248⟩,
  ⟨14459442648, -4530452228, 4201519081⟩,
  ⟨12033860948, -2440475708, 10194737547⟩,
  ⟨8952810023, 8946410, 10379044277⟩,
  ⟨6126313272, 11199236517, 11734203946⟩,
  ⟨3866618335, 30325543934, 13220929122⟩,
  ⟨2623516822, 36432150974, 14205752744⟩,
  ⟨1419347860, 55249413629, 13866094869⟩,
  ⟨608291940, 55249413629, 13866094869⟩,
  ⟨202763980, 55249413629, 13866094869⟩,
  ⟨0, 55249413629, 13866094869⟩
]⟩

/-- k90.txt -/
def k90 : Table := ⟨90, [
  ⟨0, -22134862935, -8728841726⟩,
  ⟨289298374, -22134862935, -8728841726⟩,
  ⟨867895122, -22134862935, -8728841726⟩,
  ⟨2025088618, -22134862935, -8728841726⟩,
  ⟨3828860243, -12359580806, -8496267505⟩,
  ⟨5566137772, -12444361181, -7523310298⟩,
  ⟨8671361189, -8250140032, -6320412715⟩,
  ⟨12160221976, -7229229202, -5236584171⟩,
  ⟨15856599553, -5769191906, -4224038203⟩,
  ⟨18756822766, -4539631867, -3429379504⟩,
  ⟨21003424234, -3569505257, -2725926231⟩,
  ⟨22683039733, -2770923936, -2111505428⟩,
  ⟨23851449475, -1985053629, -1558987393⟩,
  ⟨24545507054, -1340277893, -1019740902⟩,
  ⟨24789944052, -676973975, -497428719⟩,
  ⟨24599506058, 11186527, -2085017⟩,
  ⟨23979730325, 632227867, 505768787⟩,
  ⟨22928495425, 1013080736, 1056991428⟩,
  ⟨21443039446, 1078375261, 1577846527⟩,
  ⟨19531580773, -168244781, 2337436191⟩,
  ⟨17196358347, -2042856747, 3175496765⟩,
  ⟨14412670612, -4867551562, 4290747603⟩,
  ⟨11992646602, -2767506744, 10330738076⟩,
  ⟨8911952790, 114423806, 10045352820⟩,
  ⟨6101316060, 12624843240, 10881883756⟩,
  ⟨3850480927, 31835936872, 11485304017⟩,
  ⟨2612274513, 38391075041, 12653482163⟩,
  ⟨1411251359, 57529727806, 12147093928⟩,
  ⟨604822011, 57529727806, 12147093928⟩,
  ⟨201607337, 57529727806, 12147093928⟩,
  ⟨0, 57529727806, 12147093928⟩
]⟩

/-- k100.txt -/
def k100 : Table := ⟨100, [
  ⟨0, -24462205130, -7798691066⟩,
  ⟨292663450, -24462205130, -7798691066⟩,
  ⟨877990350, -24462205130, -7798691066⟩,
  ⟨2048644150, -24462205130, -7798691066⟩,
  ⟨3872672942, -13454177814, -8146301308⟩,
  ⟨5627371153, -13526048684, -7031261063⟩,
  ⟨8754932303, -8767517737, -6358317783⟩,
  ⟨12261307250, -7673851089, -5167160046⟩,
  ⟨15962070570, -5982680646, -4197569323⟩,
  ⟨18856783214, -4774390129, -3400372371⟩,
  ⟨21092699387, -3731886543, -2723262578⟩,
  ⟨22757713963, -2848126471, -2112759811⟩,
  ⟨23909029733, -2038401368, -1551283479⟩,
  ⟨24584511995, -1317692061, -1018592431⟩,
  ⟨24809417397, -629398090, -505661125⟩,
  ⟨24598889829, -10737219, 2232531⟩,
  ⟨23961064113, 672346966, 496731001⟩,
  ⟨22892271510, 1015061130, 1055556113⟩,
  ⟨21391916296, 974474203, 1595422372⟩,
  ⟨19470121060, -366695967, 2364346627⟩,
  ⟨17132275759, -2358201164, 3213077841⟩,
  ⟨14353985960, -5399841107, 4377052245⟩,
  ⟨11947637642, -3516741743, 10465766283⟩,
  ⟨8866514256, -378599104, 9677613528⟩,
  ⟨6073054454, 12475480221, 10493698413⟩,
  ⟨3827958357, 31290927369, 10375301416⟩,
  ⟨2600219400, 38566283748, 12074211959⟩,
  ⟨1403226972, 57826571874, 11414470389⟩,
  ⟨601382988, 57826571874, 11414470389⟩,
  ⟨200460996, 57826571874, 11414470389⟩,
  ⟨0, 57826571874, 11414470389⟩
]⟩

/-- k110.txt -/
def k110 : Table := ⟨110, [
  ⟨0, -26856717497, -6823402385⟩,
  ⟨293817492, -26856717497, -6823402385⟩,
  ⟨881452476, -26856717497, -6823402385⟩,
  ⟨2056722444, -26856717497, -6823402385⟩,
  ⟨3885297178, -15019075131, -7506019161⟩,
  ⟨5643009309, -14354072770, -6611399360⟩,
  ⟨8786106487, -8698390946, -6470380838⟩,
  ⟨12303470560, -7672285854, -5137704854⟩,
  ⟨16001821727, -5948002425, -4179295806⟩,
  ⟨18886886928, -4719059569, -3384572258⟩,
  ⟨21108124678, -3691414503, -2716267187⟩,
  ⟨22756911112, -2820850105, -2112369686⟩,
  ⟨23891524033, -2019245431, -1552598125⟩,
  ⟨24551311054, -1298281920, -1016745568⟩,
  ⟨24761691317, -628471442, -503866681⟩,
  ⟨24539585048, 4733240, -3218087⟩,
  ⟨23892939688, 609538482, 516739029⟩,
  ⟨22819566706, 928819668, 1053399104⟩,
  ⟨21322694728, 837110802, 1593399105⟩,
  ⟨19412043313, -407999943, 2345344658⟩,
  ⟨17083668227, -1693054112, 3093477006⟩,
  ⟨14289606958, -3659118490, 4266183725⟩,
  ⟨11919725960, -1275496912, 9980090916⟩,
  ⟨8823423449, 1113034635, 8511412385⟩,
  ⟨6051152910, 13811973105, 9292323866⟩,
  ⟨3818759085, 32107795523, 8623182493⟩,
  ⟨2585917123, 38725183471, 9767159369⟩,
  ⟨1396426444, 57827325324, 9853515508⟩,
  ⟨598468476, 57827325324, 9853515508⟩,
  ⟨199489492, 57827325324, 9853515508⟩,
  ⟨0, 57827325324, 9853515508⟩
]⟩

/-- k120.txt -/
def k120 : Table := ⟨120, [
  ⟨0, -31265459648, -5871498175⟩,
  ⟨295152718, -31265459648, -5871498175⟩,
  ⟨885458154, -31265459648, -5871498175⟩,
  ⟨2066069026, -31265459648, -5871498175⟩,
  ⟨3894964828, -18685957897, -6596894218⟩,
  ⟨5651735320, -16788731792, -6035367917⟩,
  ⟨8802858838, -9802471497, -6354904117⟩,
  ⟨12342598571, -7898099315, -5195045867⟩,
  ⟨16048135855, -6176394225, -4185651986⟩,
  ⟨18929245368, -4896297412, -3386363287⟩,
  ⟨21141020140, -3833761566, -2705054241⟩,
  ⟨22777010498, -2894739904, -2102459063⟩,
  ⟨23896684889, -2087489951, -1538374275⟩,
  ⟨24541230639, -1324374348, -1007667500⟩,
  ⟨24736480244, -641229157, -498682742⟩,
  ⟨24500519566, 13080880, -4938470⟩,
  ⟨23841630105, 588905637, 518436622⟩,
  ⟨22758972553, 908207584, 1042219739⟩,
  ⟨21257857439, 617629141, 1622241774⟩,
  ⟨19349894486, -598530873, 2365335055⟩,
  ⟨17026340983, -1558447693, 3054151662⟩,
  ⟨14236963700, -3350932990, 4169676377⟩,
  ⟨11883778170, -1490769758, 8986683441⟩,
  ⟨8767765869, -408661824, 7771426217⟩,
  ⟨6026402081, 11332831157, 9370641589⟩,
  ⟨3797726594, 28900806705, 7121402408⟩,
  ⟨2567992695, 36057868092, 7545068985⟩,
  ⟨1386498197, 55406972229, 8053094488⟩,
  ⟨594213513, 55406972229, 8053094488⟩,
  ⟨198071171, 55406972229, 8053094488⟩,
  ⟨0, 55406972229, 8053094488⟩
]⟩

/-- k130.txt -/
def k130 : Table := ⟨130, [
  ⟨0, -35462994560, -5039107740⟩,
  ⟨296630486, -35462994560, -5039107740⟩,
  ⟨889891458, -35462994560, -5039107740⟩,
  ⟨2076413402, -35462994560, -5039107740⟩,
  ⟨3907188388, -22338403625, -5795936310⟩,
  ⟨5663722568, -19116409402, -5593802685⟩,
  ⟨8827987711, -10708676826, -6369396512⟩,
  ⟨12390972963, -7890419473, -5222358259⟩,
  ⟨16098737444, -6285946038, -4198227094⟩,
  ⟨18974928637, -4936130545, -3402257986⟩,
  ⟨21175852661, -3859661990, -2721415658⟩,
  ⟨22797705687, -2928655627, -2116354403⟩,
  ⟨23902286058, -2075335345, -1551637098⟩,
  ⟨24530058839, -1370742688, -1019494282⟩,
  ⟨24710839478, -648152543, -501405561⟩,
  ⟨24461113499, 24126936, -6685725⟩,
  ⟨23789904331, 551644799, 528148461⟩,
  ⟨22698065185, 844912065, 1042216712⟩,
  ⟨21193999429, 286454638, 1677672954⟩,
  ⟨19289849492, -718111287, 2375796363⟩,
  ⟨16968171606, -1667311871, 3096076125⟩,
  ⟨14186604900, -3327713083, 4059016354⟩,
  ⟨11834992958, -1992198893, 7613055793⟩,
  ⟨8717871595, -889572436, 6810215023⟩,
  ⟨5999943223, 9585034482, 8603162523⟩,
  ⟨3765111718, 26592798039, 4992001295⟩,
  ⟨2551847479, 34309310778, 5643625571⟩,
  ⟨1373809682, 54068134835, 5917470281⟩,
  ⟨588775578, 54068134835, 5917470281⟩,
  ⟨196258526, 54068134835, 5917470281⟩,
  ⟨0, 54068134835, 5917470281⟩
]⟩

/-- k140.txt -/
def k140 : Table := ⟨140, [
  ⟨0, -39439154956, -4303817120⟩,
  ⟨298448491, -39439154956, -4303817120⟩,
  ⟨895345473, -39439154956, -4303817120⟩,
  ⟨2089139437, -39439154956, -4303817120⟩,
  ⟨3923327341, -25416123506, -5112454197⟩,
  ⟨5687019303, -20913870398, -5253589848⟩,
  ⟨8860170079, -10876386315, -5950887073⟩,
  ⟨12432422625, -7961181346, -5229806664⟩,
  ⟨16145923294, -6334131850, -4176168727⟩,
  ⟨19017296257, -4974916960, -3383844786⟩,
  ⟨21208124574, -3886101289, -2707365798⟩,
  ⟨22817274763, -2927335772, -2089518415⟩,
  ⟨23906001916, -2116915971, -1532984244⟩,
  ⟨24519538674, -1333777565, -999821904⟩,
  ⟨24684253568, -661614752, -492946506⟩,
  ⟨24421282200, 27069958, -8368412⟩,
  ⟨23738863855, 553334920, 526420154⟩,
  ⟨22638423251, 840410685, 1037370219⟩,
  ⟨21129597365, 204095770, 1688139569⟩,
  ⟨19226194159, -820450683, 2385190007⟩,
  ⟨16910669325, -1821528331, 3125686334⟩,
  ⟨14139417040, -3112238252, 4014005538⟩,
  ⟨11783093662, -2518386005, 6434517443⟩,
  ⟨8672675984, -1195668677, 6084134197⟩,
  ⟨5968477705, 8236222448, 7450652539⟩,
  ⟨3743687614, 26542873655, 3970730648⟩,
  ⟨2535626904, 35412718832, 4497122093⟩,
  ⟨1366074766, 54265303007, 5410018365⟩,
  ⟨585460614, 54265303007, 5410018365⟩,
  ⟨195153538, 54265303007, 5410018365⟩,
  ⟨0, 54265303007, 5410018365⟩
]⟩

/-- k150.txt -/
def k150 : Table := ⟨150, [
  ⟨0, -44859862937, -3552694188⟩,
  ⟨300273580, -44859862937, -3552694188⟩,
  ⟨900820740, -44859862937, -3552694188⟩,
  ⟨2101915060, -44859862937, -3552694188⟩,
  ⟨3940639191, -30029878213, -4407864166⟩,
  ⟨5709637821, -25037299593, -4668809573⟩,
  ⟨8882420445, -13423789632, -5365453042⟩,
  ⟨12450732274, -8866387132, -5061938127⟩,
  ⟨16177764798, -6371416562, -4184245081⟩,
  ⟨19046533315, -5080496414, -3366784977⟩,
  ⟨21229187876, -3953472664, -2683573229⟩,
  ⟨22825639754, -3007155697, -2077704727⟩,
  ⟨23901100702, -2158746236, -1527685962⟩,
  ⟨24500518096, -1377209901, -1000352643⟩,
  ⟨24652299284, -669105904, -496101300⟩,
  ⟨24377438195, 33868682, -8158215⟩,
  ⟨23684431917, 533631176, 528734160⟩,
  ⟨22576521559, 788712924, 1040339071⟩,
  ⟨21064670519, 120111522, 1693242254⟩,
  ⟨19163126685, -896768402, 2387097347⟩,
  ⟨16853910877, -1762993217, 3099779206⟩,
  ⟨14091928473, -2903488744, 3973838668⟩,
  ⟨11722349887, -3179387494, 5547951532⟩,
  ⟨8635545946, -2278804233, 5833086938⟩,
  ⟨5934563723, 7185718287, 6420064133⟩,
  ⟨3719719620, 25270713201, 3138692240⟩,
  ⟨2517670614, 34821726626, 3290544600⟩,
  ⟨1356336765, 52404373484, 4786911542⟩,
  ⟨581287185, 52404373484, 4786911542⟩,
  ⟨193762395, 52404373484, 4786911542⟩,
  ⟨0, 52404373484, 4786911542⟩
]⟩

/-- k160.txt -/
def k160 : Table := ⟨160, [
  ⟨0, -48357696197, -2967270960⟩,
  ⟨302636754, -48357696197, -2967270960⟩,
  ⟨907910262, -48357696197, -2967270960⟩,
  ⟨2118457278, -48357696197, -2967270960⟩,
  ⟨3967547320, -33840923455, -3804379592⟩,
  ⟨5729471569, -28973158735, -4007483069⟩,
  ⟨8892634157, -15773193646, -4846253902⟩,
  ⟨12466234876, -9339153699, -5005366249⟩,
  ⟨16206037251, -6365287077, -4244209428⟩,
  ⟨19073829973, -5062478719, -3396021979⟩,
  ⟨21248549162, -3931469320, -2709698304⟩,
  ⟨22833935467, -2966238022, -2095682272⟩,
  ⟨23896333247, -2110734494, -1532957970⟩,
  ⟨24481533063, -1340363333, -1003581876⟩,
  ⟨24619509054, -654918331, -493923273⟩,
  ⟨24332108107, 24885799, -9592825⟩,
  ⟨23629970850, 555375135, 532294573⟩,
  ⟨22514252375, 815633931, 1038313654⟩,
  ⟨20997982960, 47473358, 1715043949⟩,
  ⟨19097447759, -1048889689, 2420704296⟩,
  ⟨16796264828, -1943924413, 3131570303⟩,
  ⟨14049903880, -3083732693, 4003716178⟩,
  ⟨11646314406, -4448050752, 4558775826⟩,
  ⟨8607621308, -2947673324, 5513069972⟩,
  ⟨5895257885, 7718982153, 4528974853⟩,
  ⟨3692857018, 25142785456, 1466227693⟩,
  ⟨2496301250, 34593588010, 1557062181⟩,
  ⟨1344594923, 50657468093, 3693503673⟩,
  ⟨576254967, 50657468093, 3693503673⟩,
  ⟨192084989, 50657468093, 3693503673⟩,
  ⟨0, 50657468093, 3693503673⟩
]⟩

/-- k170.txt -/
def k170 : Table := ⟨170, [
  ⟨0, -49039066584, -2589402495⟩,
  ⟨306234989, -49039066584, -2589402495⟩,
  ⟨918704967, -49039066584, -2589402495⟩,
  ⟨2143644923, -49039066584, -2589402495⟩,
  ⟨4010368406, -34893146736, -3405125922⟩,
  ⟨5773138806, -30892245032, -3324123619⟩,
  ⟨8926843325, -17662291815, -4398741904⟩,
  ⟨12489921337, -10194102289, -4829394452⟩,
  ⟨16237624809, -6468234816, -4263520967⟩,
  ⟨19102140420, -5198967560, -3397242132⟩,
  ⟨21268112958, -4028650199, -2713811454⟩,
  ⟨22841980015, -3025319170, -2099152636⟩,
  ⟨23890844572, -2153386352, -1532413349⟩,
  ⟨24461644633, -1393995830, -1005711853⟩,
  ⟨24586894767, -671006708, -495178744⟩,
  ⟨24287903604, 29585234, -8029651⟩,
  ⟨23575425760, 552665772, 527297348⟩,
  ⟨22452565639, 790670699, 1047952587⟩,
  ⟨20931851191, -33945001, 1730872823⟩,
  ⟨19033531973, -1194704974, 2442913015⟩,
  ⟨16740759087, -1889199332, 3109677091⟩,
  ⟨14003243060, -2817274049, 4001470692⟩,
  ⟨11576254497, -5068383264, 4049689977⟩,
  ⟨8568368348, -3540839705, 5541792047⟩,
  ⟨5860149133, 5768142120, 4151157269⟩,
  ⟨3668217043, 22590370186, 1266151830⟩,
  ⟨2479012857, 31906372629, 1291204879⟩,
  ⟨1327131568, 47314788740, 2606345291⟩,
  ⟨568770672, 47314788740, 2606345291⟩,
  ⟨189590224, 47314788740, 2606345291⟩,
  ⟨0, 47314788740, 2606345291⟩
]⟩

/-- k180.txt -/
def k180 : Table := ⟨180, [
  ⟨0, -50082178028, -2228293958⟩,
  ⟨309899554, -50082178028, -2228293958⟩,
  ⟨929698662, -50082178028, -2228293958⟩,
  ⟨2169296878, -50082178028, -2228293958⟩,
  ⟨4053213467, -35976826856, -3041677996⟩,
  ⟨5821749091, -32493728800, -2865755983⟩,
  ⟨8980162968, -19324278151, -4001945992⟩,
  ⟨12530311024, -11691358273, -4442097755⟩,
  ⟨16265556091, -6930695476, -4123627443⟩,
  ⟨19130177617, -5178707745, -3408038163⟩,
  ⟨21288118479, -3994427817, -2696059699⟩,
  ⟨22848953059, -3017935338, -2088719656⟩,
  ⟨23883953759, -2152249141, -1527567164⟩,
  ⟨24441682951, -1356048520, -992389244⟩,
  ⟨24552686535, -663210762, -487945291⟩,
  ⟨24241627042, 27097819, -10947854⟩,
  ⟨23520259537, 554819486, 531736707⟩,
  ⟨22390365525, 782038390, 1041772038⟩,
  ⟨20867300836, -44907829, 1722402215⟩,
  ⟨18970183506, -1227400472, 2443200430⟩,
  ⟨16683766471, -1890443930, 3091553552⟩,
  ⟨13960777232, -3029952000, 4027740611⟩,
  ⟨11492222724, -6022305156, 3335120001⟩,
  ⟨8522453843, -3993231195, 5774594132⟩,
  ⟨5830847228, 4579451565, 4156140787⟩,
  ⟨3649947278, 19342243904, 2275900616⟩,
  ⟨2461463302, 28181245133, 2215687101⟩,
  ⟨1309637028, 42846017538, 2738225285⟩,
  ⟨561273012, 42846017538, 2738225285⟩,
  ⟨187091004, 42846017538, 2738225285⟩,
  ⟨0, 42846017538, 2738225285⟩
]⟩

/-- k190.txt -/
def k190 : Table := ⟨190, [
  ⟨0, -52507323750, -1819170263⟩,
  ⟨313290978, -52507323750, -1819170263⟩,
  ⟨939872934, -52507323750, -1819170263⟩,
  ⟨2193036846, -52507323750, -1819170263⟩,
  ⟨4091283795, -38085720485, -2650790954⟩,
  ⟨5868841730, -34104383476, -2563889087⟩,
  ⟨9037092634, -20940375033, -3639476038⟩,
  ⟨12568674208, -13274247477, -4081542720⟩,
  ⟨16303747549, -7385852308, -4059589427⟩,
  ⟨19173217447, -5184864638, -3423852048⟩,
  ⟨21324038943, -4068422171, -2689213506⟩,
  ⟨22874639894, -3048944208, -2081561615⟩,
  ⟨23897043876, -2163868732, -1520678778⟩,
  ⟨24440684060, -1367991827, -990712462⟩,
  ⟨24537972642, -669483634, -488407850⟩,
  ⟨24214261839, 34485158, -10997329⟩,
  ⟨23480902158, 531543002, 532397166⟩,
  ⟨22341660596, 710212592, 1051061753⟩,
  ⟨20812569917, -158672130, 1737195998⟩,
  ⟨18913979887, -1292369237, 2442123082⟩,
  ⟨16629619004, -1743399280, 3049418923⟩,
  ⟨13908290526, -2353907989, 3963366284⟩,
  ⟨11423213938, -5607415787, 3087282411⟩,
  ⟨8482355182, -3797392409, 6091083947⟩,
  ⟨5801432777, 2418243383, 4653535381⟩,
  ⟨3629619801, 15386503515, 3263110627⟩,
  ⟨2446845038, 23746573389, 2695918257⟩,
  ⟨1284458259, 37823753835, 1626662482⟩,
  ⟨550482111, 37823753835, 1626662482⟩,
  ⟨183494037, 37823753835, 1626662482⟩,
  ⟨0, 37823753835, 1626662482⟩
]⟩

/-- k200.txt -/
def k200 : Table := ⟨200, [
  ⟨0, -54553094178, -1458851000⟩,
  ⟨316884959, -54553094178, -1458851000⟩,
  ⟨950654877, -54553094178, -1458851000⟩,
  ⟨2218194713, -54553094178, -1458851000⟩,
  ⟨4131870270, -39855758491, -2306371781⟩,
  ⟨5918391720, -35615293328, -2281453367⟩,
  ⟨9097198773, -22425171815, -3311505280⟩,
  ⟨12614319940, -14665874037, -3758944615⟩,
  ⟨16348491919, -7839875506, -3976323115⟩,
  ⟨19219140579, -5193908130, -3415436660⟩,
  ⟨21362386027, -4084193035, -2672487624⟩,
  ⟨22900942102, -3065240556, -2063976860⟩,
  ⟨23909506354, -2187003385, -1510983714⟩,
  ⟨24438959944, -1383058541, -982260162⟩,
  ⟨24522251098, -680132325, -485251494⟩,
  ⟨24185885891, 40857188, -12451863⟩,
  ⟨23441003346, 516703573, 535058946⟩,
  ⟨22292451368, 679577491, 1045496658⟩,
  ⟨20757989433, -215644967, 1735380348⟩,
  ⟨18857546999, -1280776421, 2422128440⟩,
  ⟨16574819345, -1621417523, 3010788827⟩,
  ⟨13858174117, -1982552476, 3870969606⟩,
  ⟨11369936615, -5715217025, 3114536692⟩,
  ⟨8447821733, -3498929423, 5896236161⟩,
  ⟨5771654860, 785886714, 5112994095⟩,
  ⟨3600270507, 12104716577, 3284917900⟩,
  ⟨2427479011, 19652023026, 2645035836⟩,
  ⟨1279729836, 32916233149, 2561338160⟩,
  ⟨548455644, 32916233149, 2561338160⟩,
  ⟨182818548, 32916233149, 2561338160⟩,
  ⟨0, 32916233149, 2561338160⟩
]⟩

/-- k210.txt -/
def k210 : Table := ⟨210, [
  ⟨0, -56540143010, -1124998872⟩,
  ⟨320721299, -56540143010, -1124998872⟩,
  ⟨962163897, -56540143010, -1124998872⟩,
  ⟨2245049093, -56540143010, -1124998872⟩,
  ⟨4175973827, -41697947144, -1980873005⟩,
  ⟨5970818661, -37328171510, -1929601436⟩,
  ⟨9156789169, -24098927688, -2995719168⟩,
  ⟨12664753312, -16150011686, -3454092824⟩,
  ⟨16390752627, -8668857887, -3848844695⟩,
  ⟨19258860893, -5487316993, -3401072189⟩,
  ⟨21397785119, -4166306756, -2692757419⟩,
  ⟨22925787270, -3133757644, -2072820521⟩,
  ⟨23921781439, -2225215455, -1517041183⟩,
  ⟨24437443138, -1410715411, -985827447⟩,
  ⟨24507383313, -679719094, -487645830⟩,
  ⟨24158086307, 40317174, -10179145⟩,
  ⟨23401398988, 518450398, 528362410⟩,
  ⟨22243639359, 679977131, 1048168599⟩,
  ⟨20701552831, -264230137, 1744345718⟩,
  ⟨18798937859, -1390926772, 2436462810⟩,
  ⟨16520260944, -1567100602, 2982876132⟩,
  ⟨13811846571, -1332091399, 3760150756⟩,
  ⟨11322559402, -5273414002, 3069197479⟩,
  ⟨8413707352, -2290470655, 5597752907⟩,
  ⟨5742253167, 437608341, 5157559716⟩,
  ⟨3577067695, 9713223845, 3570261988⟩,
  ⟨2410139116, 16297824212, 3162911499⟩,
  ⟨1263324342, 28698869510, 2633849187⟩,
  ⟨541424718, 28698869510, 2633849187⟩,
  ⟨180474906, 28698869510, 2633849187⟩,
  ⟨0, 28698869510, 2633849187⟩
]⟩

/-- k220.txt -/
def k220 : Table := ⟨220, [
  ⟨0, -58417442541, -817408985⟩,
  ⟨324633072, -58417442541, -817408985⟩,
  ⟨973899216, -58417442541, -817408985⟩,
  ⟨2272431504, -58417442541, -817408985⟩,
  ⟨4220412741, -43261601706, -1691369432⟩,
  ⟨6027141315, -38382377579, -1724378405⟩,
  ⟨9228636841, -24950315817, -2747288385⟩,
  ⟨12737903121, -17270228071, -3190160080⟩,
  ⟨16445374523, -9506914220, -3637831002⟩,
  ⟨19305204221, -5707203879, -3342747201⟩,
  ⟨21439035992, -4101915526, -2709631867⟩,
  ⟨22955275173, -3091090635, -2077047532⟩,
  ⟨23937616895, -2184270121, -1518183559⟩,
  ⟨24438864264, -1364760232, -983088056⟩,
  ⟨24493676360, -673793941, -485504529⟩,
  ⟨24131017048, 40668099, -11690884⟩,
  ⟨23363205939, 511121545, 532268065⟩,
  ⟨22196003419, 638436291, 1053686239⟩,
  ⟨20647687521, -338453406, 1759524053⟩,
  ⟨18742305630, -1454900372, 2448104015⟩,
  ⟨16465280813, -1575515503, 2981339766⟩,
  ⟨13763561924, -1408700995, 3747886941⟩,
  ⟨11272874511, -5310360658, 3074550399⟩,
  ⟨8374584418, -1411600311, 5348474412⟩,
  ⟨5713039811, -163671769, 5201759989⟩,
  ⟨3554209625, 7393877715, 3944665470⟩,
  ⟨2391127209, 13005004310, 3578187128⟩,
  ⟨1250581738, 24220892049, 3149707924⟩,
  ⟨535963602, 24220892049, 3149707924⟩,
  ⟨178654534, 24220892049, 3149707924⟩,
  ⟨0, 24220892049, 3149707924⟩
]⟩

/-- k230.txt -/
def k230 : Table := ⟨230, [
  ⟨0, -60510488172, -514711640⟩,
  ⟨328402109, -60510488172, -514711640⟩,
  ⟨985206327, -60510488172, -514711640⟩,
  ⟨2298814763, -60510488172, -514711640⟩,
  ⟨4262388999, -44865080463, -1416902925⟩,
  ⟨6081062083, -39545319230, -1624362286⟩,
  ⟨9301827533, -25875314255, -2511946396⟩,
  ⟨12819230030, -18296106481, -2949000855⟩,
  ⟨16501174059, -10529323794, -3396871807⟩,
  ⟨19350231268, -6083132667, -3270273374⟩,
  ⟨21478502106, -4130931088, -2711700807⟩,
  ⟨22982688870, -3143009181, -2064726592⟩,
  ⟨23950825737, -2218493409, -1502314115⟩,
  ⟨24437254780, -1399300959, -979929744⟩,
  ⟨24478530399, -682375797, -480673608⟩,
  ⟨24103093099, 41901159, -12379095⟩,
  ⟨23324273988, 514771161, 530189988⟩,
  ⟨22148124073, 656658966, 1044041499⟩,
  ⟨20593741480, -308555260, 1743191809⟩,
  ⟨18685549167, -1403317870, 2424426815⟩,
  ⟨16410362904, -1528381267, 2953558274⟩,
  ⟨13718013995, -1204006897, 3687929360⟩,
  ⟨11226819715, -4669061399, 2954044215⟩,
  ⟨8335187222, -345074942, 5102391576⟩,
  ⟨5687231219, -606478803, 5392072129⟩,
  ⟨3529996493, 5057959519, 4440901108⟩,
  ⟨2372444410, 9538340503, 4059706881⟩,
  ⟨1240708833, 19778883309, 3958541787⟩,
  ⟨531732357, 19778883309, 3958541787⟩,
  ⟨177244119, 19778883309, 3958541787⟩,
  ⟨0, 19778883309, 3958541787⟩
]⟩

/-- k240.txt -/
def k240 : Table := ⟨240, [
  ⟨0, -62228931401, -248782551⟩,
  ⟨332586145, -62228931401, -248782551⟩,
  ⟨997758435, -62228931401, -248782551⟩,
  ⟨2328103015, -62228931401, -248782551⟩,
  ⟨4310215068, -46332098447, -1165472254⟩,
  ⟨6140265731, -40700262940, -1407607869⟩,
  ⟨9374983972, -26899833792, -2286032366⟩,
  ⟨12893018091, -19286734740, -2725041162⟩,
  ⟨16562195000, -11296528342, -3185795827⟩,
  ⟨19393779052, -6636607005, -3144474938⟩,
  ⟨21511886787, -4324197928, -2672062235⟩,
  ⟨23007140168, -3144235542, -2063035313⟩,
  ⟨23961686060, -2228168945, -1496144846⟩,
  ⟨24434260628, -1402612775, -968874487⟩,
  ⟨24461292836, -687452362, -475259971⟩,
  ⟨24073387800, 35257246, -12705388⟩,
  ⟨23284844690, 546423378, 526081523⟩,
  ⟨22099699549, 648399889, 1050748679⟩,
  ⟨20538962524, -324575884, 1749039369⟩,
  ⟨18628190542, -1462853117, 2438981259⟩,
  ⟨16355745663, -1554735094, 2953327239⟩,
  ⟨13673822388, -982778645, 3637151467⟩,
  ⟨11180564434, -4158195537, 2878800572⟩,
  ⟨8296542694, 469812438, 4896892796⟩,
  ⟨5655236071, -1066370292, 5530650096⟩,
  ⟨3505618787, 3957440631, 4661704522⟩,
  ⟨2354863450, 7501453568, 4419871182⟩,
  ⟨1226281973, 16308401906, 4190746026⟩,
  ⟨525549417, 16308401906, 4190746026⟩,
  ⟨175183139, 16308401906, 4190746026⟩,
  ⟨0, 16308401906, 4190746026⟩
]⟩

/-- k250.txt -/
def k250 : Table := ⟨250, [
  ⟨0, -63837835924, -2516818⟩,
  ⟨336890594, -63837835924, -2516818⟩,
  ⟨1010671782, -63837835924, -2516818⟩,
  ⟨2358234158, -63837835924, -2516818⟩,
  ⟨4359486085, -47739779921, -930810033⟩,
  ⟨6199220876, -42078974832, -1154547182⟩,
  ⟨9445033481, -28099827698, -2063346433⟩,
  ⟨12966489770, -20284440466, -2514020163⟩,
  ⟨16616415251, -12243193066, -2977718103⟩,
  ⟨19435236530, -7119960415, -3053764076⟩,
  ⟨21545177749, -4447865355, -2655658184⟩,
  ⟨23030809064, -3119777528, -2063118583⟩,
  ⟨23970186677, -2243656874, -1499886025⟩,
  ⟨24429652895, -1377870340, -977926150⟩,
  ⟨24443938442, -649507173, -484031492⟩,
  ⟨24042690644, 24933922, -11390853⟩,
  ⟨23244479631, 549771485, 529594904⟩,
  ⟨22050889897, 641415798, 1058985773⟩,
  ⟨20483947690, -332552241, 1754453582⟩,
  ⟨18570616105, -1481124954, 2441190177⟩,
  ⟨16301105342, -1579369981, 2948669890⟩,
  ⟨13629265958, -1013050061, 3621989624⟩,
  ⟨11135116648, -3978695830, 2998831716⟩,
  ⟨8255288827, 789995092, 4821162664⟩,
  ⟨5624975846, -1181076965, 5637721039⟩,
  ⟨3483209541, 3949641385, 4720607908⟩,
  ⟨2341846926, 7175973587, 4565443243⟩,
  ⟨1215151147, 14067875419, 4402515545⟩,
  ⟨520779063, 14067875419, 4402515545⟩,
  ⟨173593021, 14067875419, 4402515545⟩,
  ⟨0, 14067875419, 4402515545⟩
]⟩

/-- k260.txt -/
def k260 : Table := ⟨260, [
  ⟨0, -65477112285, 233693507⟩,
  ⟨341219938, -65477112285, 233693507⟩,
  ⟨1023659814, -65477112285, 233693507⟩,
  ⟨2388539566, -65477112285, 233693507⟩,
  ⟨4408981802, -49077413629, -711993909⟩,
  ⟨6259444859, -43294842021, -956758789⟩,
  ⟨9518692135, -29179882572, -1859383574⟩,
  ⟨13041538687, -21212681557, -2318811635⟩,
  ⟨16678436745, -13041164687, -2790021554⟩,
  ⟨19481071219, -7613697079, -2955194927⟩,
  ⟨21582501435, -4569024794, -2633842695⟩,
  ⟨23057690909, -3128634243, -2069186159⟩,
  ⟨23984333775, -2226849537, -1489278532⟩,
  ⟨24428003115, -1391886558, -966858574⟩,
  ⟨24427343328, -681005575, -473421414⟩,
  ⟨24014294340, 44181696, -13071311⟩,
  ⟨23203372117, 504278791, 525706658⟩,
  ⟨22001709248, 560743958, 1056763535⟩,
  ⟨20430567792, -399419001, 1752637729⟩,
  ⟨18514647558, -1455723474, 2421587882⟩,
  ⟨16245108926, -1773716394, 2982828127⟩,
  ⟨13581061257, -1676120261, 3707948517⟩,
  ⟨11076211955, -4749535993, 3031424351⟩,
  ⟨8207322035, -19526858, 4780034987⟩,
  ⟨5583364339, -1410438206, 5352205961⟩,
  ⟨3457859056, 3145357443, 4649241829⟩,
  ⟨2320037139, 6262524464, 4618576479⟩,
  ⟨1198756804, 11469444017, 4393245781⟩,
  ⟨513752916, 11469444017, 4393245781⟩,
  ⟨171250972, 11469444017, 4393245781⟩,
  ⟨0, 11469444017, 4393245781⟩
]⟩

/-- k270.txt -/
def k270 : Table := ⟨270, [
  ⟨0, -66829202953, 442848359⟩,
  ⟨345890122, -66829202953, 442848359⟩,
  ⟨1037670366, -66829202953, 442848359⟩,
  ⟨2421230854, -66829202953, 442848359⟩,
  ⟨4464212319, -50296290012, -510520850⟩,
  ⟨6323817910, -44673583457, -619745830⟩,
  ⟨9590629879, -30335255977, -1661572409⟩,
  ⟨13117458209, -22060578987, -2138731049⟩,
  ⟨16738542286, -13828440602, -2613436703⟩,
  ⟨19526857700, -8061808012, -2874649613⟩,
  ⟨21620182960, -4655020732, -2613052966⟩,
  ⟨23083368631, -3128236209, -2070749250⟩,
  ⟨23996099876, -2218345218, -1486880467⟩,
  ⟨24424619530, -1384763040, -964769026⟩,
  ⟨24409955239, -673729806, -475875962⟩,
  ⟨23984391300, 52818785, -11948335⟩,
  ⟨23161340198, 462454666, 523669302⟩,
  ⟨21951815700, 478345330, 1055845740⟩,
  ⟨20376758837, -421186901, 1737318341⟩,
  ⟨18458699442, -1431992164, 2401906064⟩,
  ⟨16190023834, -1805010316, 2973602111⟩,
  ⟨13531352704, -2206587187, 3729989887⟩,
  ⟨11013455757, -5670689982, 3175623261⟩,
  ⟨8157748120, -1331367912, 4925873632⟩,
  ⟨5522089869, -2627676093, 5453969035⟩,
  ⟨3419872265, 616933386, 4889003609⟩,
  ⟨2292501275, 3753916908, 4968989232⟩,
  ⟨1181114333, 7997075038, 4673460050⟩,
  ⟨506191857, 7997075038, 4673460050⟩,
  ⟨168730619, 7997075038, 4673460050⟩,
  ⟨0, 7997075038, 4673460050⟩
]⟩

/-- k280.txt -/
def k280 : Table := ⟨280, [
  ⟨0, -68352960709, 652531906⟩,
  ⟨350516481, -68352960709, 652531906⟩,
  ⟨1051549443, -68352960709, 652531906⟩,
  ⟨2453615367, -68352960709, 652531906⟩,
  ⟨4518131811, -51590337315, -314083539⟩,
  ⟨6387692665, -45955305871, -346848690⟩,
  ⟨9664120845, -31416930795, -1477381542⟩,
  ⟨13194163113, -22879785295, -1969675409⟩,
  ⟨16800736466, -14564417305, -2449180492⟩,
  ⟨19573829757, -8526922780, -2795414638⟩,
  ⟨21658871182, -4757495037, -2592812109⟩,
  ⟨23109789742, -3144824040, -2070440912⟩,
  ⟨24008501000, -2215764294, -1479136661⟩,
  ⟨24421542212, -1386847370, -956937916⟩,
  ⟨24392447075, -674215101, -473443655⟩,
  ⟨23954277593, 52139113, -11611553⟩,
  ⟨23120631663, 465658649, 519889867⟩,
  ⟨21902756641, 441664389, 1059532870⟩,
  ⟨20323611253, -473170328, 1738549634⟩,
  ⟨18404898569, -1383647304, 2385381651⟩,
  ⟨16137560195, -1682619215, 2944560243⟩,
  ⟨13484827084, -2028061619, 3705063657⟩,
  ⟨10962704587, -5440751578, 3166210683⟩,
  ⟨8115763001, -1050016669, 4822115675⟩,
  ⟨5482986689, -2863659966, 5497832473⟩,
  ⟨3390223178, -1431341881, 5282425198⟩,
  ⟨2270269741, 1474905530, 5348043605⟩,
  ⟨1168081600, 4566804096, 5222483112⟩,
  ⟨500606400, 4566804096, 5222483112⟩,
  ⟨166868800, 4566804096, 5222483112⟩,
  ⟨0, 4566804096, 5222483112⟩
]⟩

/-- k290.txt -/
def k290 : Table := ⟨290, [
  ⟨0, -69600761018, 837901272⟩,
  ⟨355193599, -69600761018, 837901272⟩,
  ⟨1065580797, -69600761018, 837901272⟩,
  ⟨2486355193, -69600761018, 837901272⟩,
  ⟨4571306637, -52480826644, -149318484⟩,
  ⟨6453321333, -46624609751, -235349696⟩,
  ⟨9746547763, -31962677108, -1332496067⟩,
  ⟨13276929601, -23486252305, -1821288480⟩,
  ⟨16873685010, -15123735467, -2303512398⟩,
  ⟨19629815865, -8891859071, -2662873092⟩,
  ⟨21695013093, -5069697610, -2526091814⟩,
  ⟨23133430763, -3225886871, -2050967020⟩,
  ⟨24018805441, -2216989090, -1476979644⟩,
  ⟨24416778245, -1388837519, -951002922⟩,
  ⟨24373156313, -681010273, -472237498⟩,
  ⟨23922743438, 50654055, -11473071⟩,
  ⟨23078957452, 478394053, 518129782⟩,
  ⟨21852260292, 352758679, 1074854583⟩,
  ⟨20269123039, -545922270, 1744854518⟩,
  ⟨18350133078, -1369381482, 2370784205⟩,
  ⟨16085864569, -1519599382, 2904668905⟩,
  ⟨13437859686, -1727628184, 3616115892⟩,
  ⟨10890912575, -5613849675, 3118526576⟩,
  ⟨8069759792, -1696646299, 5177889478⟩,
  ⟨5415575822, -6005508041, 6338825923⟩,
  ⟨3344773449, -5890992736, 6242762105⟩,
  ⟨2241355261, -2725605253, 6270646592⟩,
  ⟨1152687431, -741629187, 6341646766⟩,
  ⟨494008899, -741629187, 6341646766⟩,
  ⟨164669633, -741629187, 6341646766⟩,
  ⟨0, -741629187, 6341646766⟩
]⟩

/-- k300.txt -/
def k300 : Table := ⟨300, [
  ⟨0, -71065035445, 1090323257⟩,
  ⟨359850222, -71065035445, 1090323257⟩,
  ⟨1079550666, -71065035445, 1090323257⟩,
  ⟨2518951554, -71065035445, 1090323257⟩,
  ⟨4625285698, -53508207422, 15779401⟩,
  ⟨6519368477, -47520584198, -49502168⟩,
  ⟨9825972786, -32716140220, -1183193624⟩,
  ⟨13357899800, -24172947992, -1675836171⟩,
  ⟨16943032088, -15789621872, -2159260060⟩,
  ⟨19680230984, -9496382523, -2522159244⟩,
  ⟨21726258778, -5497325069, -2450102007⟩,
  ⟨23152708459, -3361259312, -2032425976⟩,
  ⟨24025973230, -2222725875, -1481147722⟩,
  ⟨24409589931, -1393373623, -949022579⟩,
  ⟨24351902749, -675148220, -466601768⟩,
  ⟨23888232131, 49318913, -11394761⟩,
  ⟨23033664117, 477872568, 512180812⟩,
  ⟨21798571705, 248098156, 1089857587⟩,
  ⟨20212235640, -638371483, 1741974017⟩,
  ⟨18295572265, -1212803840, 2302708625⟩,
  ⟨16033920164, -1553102094, 2948836444⟩,
  ⟨13388965587, -1978628152, 3596553469⟩,
  ⟨10824748440, -5971210006, 3115501197⟩,
  ⟨8021000311, -2160366995, 5348777895⟩,
  ⟨5374798341, -7102236524, 6655267544⟩,
  ⟨3313027639, -8454046909, 6847587986⟩,
  ⟨2219024040, -5150512533, 6753813928⟩,
  ⟨1140792926, -4603255463, 7149485046⟩,
  ⟨488911254, -4603255463, 7149485046⟩,
  ⟨162970418, -4603255463, 7149485046⟩,
  ⟨0, -4603255463, 7149485046⟩
]⟩

/-- k310.txt -/
def k310 : Table := ⟨310, [
  ⟨0, -72308891006, 1379097649⟩,
  ⟨364531137, -72308891006, 1379097649⟩,
  ⟨1093593411, -72308891006, 1379097649⟩,
  ⟨2551717959, -72308891006, 1379097649⟩,
  ⟨4679878224, -54237899204, 156881782⟩,
  ⟨6586354775, -48234179513, 129311161⟩,
  ⟨9906328308, -33319347734, -1049384950⟩,
  ⟨13443149377, -24572695974, -1553759980⟩,
  ⟨17017325474, -16220409737, -2035393951⟩,
  ⟨19737514650, -9864120651, -2401928894⟩,
  ⟨21765119930, -5731072433, -2374159704⟩,
  ⟨23177962675, -3381475350, -1997367183⟩,
  ⟨24036363161, -2176539482, -1466913352⟩,
  ⟨24403668897, -1365051648, -934548246⟩,
  ⟨24330806723, -663065509, -457412823⟩,
  ⟨23854221020, 53718587, -11099999⟩,
  ⟨22988671849, 448191161, 501812819⟩,
  ⟨21747343484, 147215139, 1095330057⟩,
  ⟨20159748532, -664996339, 1734755439⟩,
  ⟨18242300841, -1064007099, 2268592473⟩,
  ⟨15978262690, -1679154509, 2972274712⟩,
  ⟨13341129269, -2746076150, 3682715327⟩,
  ⟨10766412383, -6898301855, 3305733226⟩,
  ⟨7968668106, -3247102687, 5410817886⟩,
  ⟨5340130986, -7333572875, 6584751045⟩,
  ⟨3284804104, -9481317564, 6982753750⟩,
  ⟨2199128091, -6145088656, 6705064699⟩,
  ⟨1130285856, -6987434609, 7488852375⟩,
  ⟨484408224, -6987434609, 7488852375⟩,
  ⟨161469408, -6987434609, 7488852375⟩,
  ⟨0, -6987434609, 7488852375⟩
]⟩

/-- k320.txt -/
def k320 : Table := ⟨320, [
  ⟨0, -74295015407, 1724941924⟩,
  ⟨368827920, -74295015407, 1724941924⟩,
  ⟨1106483760, -74295015407, 1724941924⟩,
  ⟨2581795440, -74295015407, 1724941924⟩,
  ⟨4728742448, -55485838375, 321679811⟩,
  ⟨6650024518, -48880480687, 193069459⟩,
  ⟨9987617063, -33836585570, -926722759⟩,
  ⟨13525459453, -25026837558, -1434736230⟩,
  ⟨17088510703, -16764686297, -1911172575⟩,
  ⟨19787257537, -10366177083, -2280142138⟩,
  ⟨21799963326, -5998074388, -2320873890⟩,
  ⟨23200708403, -3451902833, -1974774617⟩,
  ⟨24044855659, -2184837150, -1456474592⟩,
  ⟨24397029969, -1373416212, -925332980⟩,
  ⟨24309821500, -671531317, -449418630⟩,
  ⟨23821317524, 63174981, -12951255⟩,
  ⟨22945431486, 418831393, 501223650⟩,
  ⟨21697549203, 126242627, 1088784200⟩,
  ⟨20106955283, -605278642, 1713960425⟩,
  ⟨18187037086, -995930196, 2255692598⟩,
  ⟨15922941800, -1720186311, 2956606214⟩,
  ⟨13295176781, -3435387784, 3806699786⟩,
  ⟨10714429655, -7526542474, 3474003523⟩,
  ⟨7921489450, -3814272298, 5413115933⟩,
  ⟨5306577670, -7412216910, 6512427989⟩,
  ⟨3261730780, -9101482103, 6821684464⟩,
  ⟨2182883054, -5881515415, 6560534170⟩,
  ⟨1121202621, -8505614219, 7750438670⟩,
  ⟨480515409, -8505614219, 7750438670⟩,
  ⟨160171803, -8505614219, 7750438670⟩,
  ⟨0, -8505614219, 7750438670⟩
]⟩

/-- k325.txt -/
def k325 : Table := ⟨325, [
  ⟨0, -73847750046, 1762142382⟩,
  ⟨371517129, -73847750046, 1762142382⟩,
  ⟨1114551387, -73847750046, 1762142382⟩,
  ⟨2600619903, -73847750046, 1762142382⟩,
  ⟨4760725711, -55255743737, 352686912⟩,
  ⟨6687136913, -48966868666, 326634265⟩,
  ⟨10029626731, -33873063729, -880343757⟩,
  ⟨13569175565, -25092398897, -1386680149⟩,
  ⟨17127311446, -16831198119, -1863061684⟩,
  ⟨19818499083, -10407598525, -2233478082⟩,
  ⟨21820588359, -6069400839, -2287342337⟩,
  ⟨23214025051, -3445456082, -1956348400⟩,
  ⟨24049471725, -2182412108, -1446423341⟩,
  ⟨24393953579, -1366429193, -919331646⟩,
  ⟨24299411220, -668364186, -445197895⟩,
  ⟨23804704207, 61324460, -13264294⟩,
  ⟨22924348692, 423066346, 498255071⟩,
  ⟨21673160748, 145740919, 1083890981⟩,
  ⟨20079873531, -574171784, 1708681052⟩,
  ⟨18158330941, -1022325761, 2263413431⟩,
  ⟨15895611150, -1805810731, 2968758242⟩,
  ⟨13273631889, -3345443085, 3764605691⟩,
  ⟨10693458233, -7319657736, 3442078095⟩,
  ⟨7902038380, -3490447519, 5279231284⟩,
  ⟨5291233068, -7031407877, 6385434603⟩,
  ⟨3251035921, -8607035390, 6664933378⟩,
  ⟨2175621835, -5391612392, 6419898766⟩,
  ⟨1117074763, -9619171614, 7964135427⟩,
  ⟨478746327, -9619171614, 7964135427⟩,
  ⟨159582109, -9619171614, 7964135427⟩,
  ⟨0, -9619171614, 7964135427⟩
]⟩

def kTables : List Table := [
  k70, k80, k90, k100, k110, k120, k130,
  k140, k150, k160, k170, k180, k190, k200,
  k210, k220, k230, k240, k250, k260, k270,
  k280, k290, k300, k310, k320, k325]

/-- g15.txt -/
def g15 : Table := ⟨15, [
  ⟨0, -16879334482, -3796210020⟩,
  ⟨264860843, -16879334482, -3796210020⟩,
  ⟨794582529, -16879334482, -3796210020⟩,
  ⟨1854025901, -16879334482, -3796210020⟩,
  ⟨3497925761, -14701942036, -2294681976⟩,
  ⟨5130258436, -13505773977, -2219945400⟩,
  ⟨8079678201, -10987384362, -1733678084⟩,
  ⟨11486601876, -9349090904, -1491864744⟩,
  ⟨15193381727, -7597173739, -1210494664⟩,
  ⟨18179803009, -6197297320, -987912888⟩,
  ⟨20560665130, -4990149606, -795921144⟩,
  ⟨22405295965, -3889967566, -619468138⟩,
  ⟨23757109579, -2865109693, -457531262⟩,
  ⟨24644087843, -1893320132, -300989428⟩,
  ⟨25082819667, -945805955, -150519612⟩,
  ⟨25081047599, -458431, -65758⟩,
  ⟨24638828418, 947639679, 150782644⟩,
  ⟨23748247772, 1924446740, 306164003⟩,
  ⟨22392690716, 2941733711, 467948475⟩,
  ⟨20544197096, 4056193566, 645088099⟩,
  ⟨18159000516, 5169888761, 824743727⟩,
  ⟨15230621041, 5484272823, 967178451⟩,
  ⟨12192244472, 6734189132, 1034918507⟩,
  ⟨9352963534, 10860362497, 2858581947⟩,
  ⟨6388649265, 11591496148, 2259230904⟩,
  ⟨3904446869, 13779354310, 6137485500⟩,
  ⟨2692244325, 14321209833, 5899004574⟩,
  ⟨1462309947, 22136106638, 7110260763⟩,
  ⟨626704263, 22136106638, 7110260763⟩,
  ⟨208901421, 22136106638, 7110260763⟩,
  ⟨0, 22136106638, 7110260763⟩
]⟩

/-- g500.txt -/
def g500 : Table := ⟨500, [
  ⟨0, -16981646527, -3792721527⟩,
  ⟨266327386, -16981646527, -3792721527⟩,
  ⟨798982158, -16981646527, -3792721527⟩,
  ⟨1864291702, -16981646527, -3792721527⟩,
  ⟨3516598200, -14690775654, -2295762299⟩,
  ⟨5154720801, -13426332640, -2221558311⟩,
  ⟨8113230601, -11140674491, -1738563774⟩,
  ⟨11526127387, -9438529398, -1495974943⟩,
  ⟨15234759864, -7627695164, -1210670824⟩,
  ⟨18218721879, -6249737062, -990520501⟩,
  ⟨20594452472, -5024795056, -797175422⟩,
  ⟨22431906451, -3934515703, -624380038⟩,
  ⟨23775569573, -2886640067, -458689544⟩,
  ⟨24653664018, -1902802170, -303081595⟩,
  ⟨25083341098, -925243498, -147115211⟩,
  ⟨25072882875, -1444006, -141443⟩,
  ⟨24622433741, 931019522, 147680983⟩,
  ⟨23724648392, 1944655385, 309664647⟩,
  ⟨22363753092, 2952052522, 469685514⟩,
  ⟨20511391579, 4068918385, 649838691⟩,
  ⟨18125566570, 5113442209, 803861272⟩,
  ⟨15215114600, 5234391612, 948651483⟩,
  ⟨12374403241, 5912620280, 294369292⟩,
  ⟨9268141348, 10155202286, 1716306614⟩,
  ⟨6346062491, 11070087443, 2046077157⟩,
  ⟨4004798088, 13816923606, 7175968767⟩,
  ⟨2737639429, 14609279962, 7325526974⟩,
  ⟨1484188125, 22755834746, 8588116571⟩,
  ⟨636080625, 22755834746, 8588116571⟩,
  ⟨212026875, 22755834746, 8588116571⟩,
  ⟨0, 22755834746, 8588116571⟩
]⟩

/-- g1000.txt -/
def g1000 : Table := ⟨1000, [
  ⟨0, -17216415641, -3865896295⟩,
  ⟨267858926, -17216415641, -3865896295⟩,
  ⟨803576778, -17216415641, -3865896295⟩,
  ⟨1875012482, -17216415641, -3865896295⟩,
  ⟨3536210909, -14919774762, -2362319522⟩,
  ⟨5179773715, -13610477565, -2338600592⟩,
  ⟨8146804296, -11187298739, -1718948290⟩,
  ⟨11565320335, -9462275525, -1498109256⟩,
  ⟨15274563338, -7662627050, -1210443142⟩,
  ⟨18254847279, -6229019939, -986932433⟩,
  ⟨20624132059, -5004864722, -793615189⟩,
  ⟨22453198926, -3918666129, -621101774⟩,
  ⟨23787103600, -2882493080, -456605894⟩,
  ⟨24654544132, -1886547365, -299503971⟩,
  ⟨25073212213, -958512878, -152355919⟩,
  ⟨25051733922, 4681653, 689629⟩,
  ⟨24590603842, 939786266, 149597403⟩,
  ⟨23682888172, 1920648083, 306291536⟩,
  ⟨22312560982, 2923497655, 466606308⟩,
  ⟨20453032257, 4048685985, 647724106⟩,
  ⟨18061209515, 5039261815, 808078697⟩,
  ⟨15166988887, 4817563506, 945905987⟩,
  ⟨12405565734, 5708078106, 656743398⟩,
  ⟨9188571538, 10666725616, 3394647636⟩,
  ⟨6325997595, 12447857512, 3957041838⟩,
  ⟨4001519114, 15116751331, 9791744080⟩,
  ⟨2717931976, 16144752515, 10688118063⟩,
  ⟨1482227628, 25433256879, 12648161180⟩,
  ⟨635240412, 25433256879, 12648161180⟩,
  ⟨211746804, 25433256879, 12648161180⟩,
  ⟨0, 25433256879, 12648161180⟩
]⟩

/-- g1500.txt -/
def g1500 : Table := ⟨1500, [
  ⟨0, -17585856919, -3898836486⟩,
  ⟨269361880, -17585856919, -3898836486⟩,
  ⟨808085640, -17585856919, -3898836486⟩,
  ⟨1885533160, -17585856919, -3898836486⟩,
  ⟨3555105354, -15236045283, -2387251793⟩,
  ⟨5204284068, -13953301723, -2373089203⟩,
  ⟨8179964955, -11238008884, -1724383321⟩,
  ⟨11603919877, -9580337896, -1507849309⟩,
  ⟨15312827325, -7676609566, -1213849864⟩,
  ⟨18289214792, -6341839067, -996405546⟩,
  ⟨20653592854, -5058217427, -798196751⟩,
  ⟨22474877680, -3958471015, -626623472⟩,
  ⟨23800760858, -2883378914, -458465704⟩,
  ⟨24659605284, -1873344071, -296472879⟩,
  ⟨25069582542, -961800393, -152678803⟩,
  ⟨25039856272, 2979480, 363804⟩,
  ⟨24570859157, 949882473, 151223587⟩,
  ⟨23656294450, 1915835076, 305487726⟩,
  ⟨22280506351, 2922066639, 468450761⟩,
  ⟨20417488877, 3953630570, 625876636⟩,
  ⟨18032118584, 4846989951, 792813408⟩,
  ⟨15122911452, 4430922693, 1017295924⟩,
  ⟨12462406823, 4963230643, 522303098⟩,
  ⟨9081028696, 10165107048, 3796443350⟩,
  ⟨6339601133, 12958493481, 5863778300⟩,
  ⟨3988401843, 16192623331, 12351018948⟩,
  ⟨2709273858, 17157069590, 13380016832⟩,
  ⟨1476175267, 26906257895, 14365929083⟩,
  ⟨632646543, 26906257895, 14365929083⟩,
  ⟨210882181, 26906257895, 14365929083⟩,
  ⟨0, 26906257895, 14365929083⟩
]⟩

/-- g2000.txt -/
def g2000 : Table := ⟨2000, [
  ⟨0, -17751690651, -3892205489⟩,
  ⟨270933533, -17751690651, -3892205489⟩,
  ⟨812800599, -17751690651, -3892205489⟩,
  ⟨1896534731, -17751690651, -3892205489⟩,
  ⟨3575215675, -15264133595, -2389760384⟩,
  ⟨5230474434, -13917567698, -2388962494⟩,
  ⟨8215905689, -11345378775, -1711950089⟩,
  ⟨11645468360, -9599285016, -1499670532⟩,
  ⟨15357143189, -7744451369, -1209662707⟩,
  ⟨18330681022, -6288514896, -986258158⟩,
  ⟨20688098781, -5056567661, -795816842⟩,
  ⟨22501695238, -3921792662, -618300548⟩,
  ⟨23817688145, -2897955879, -458319981⟩,
  ⟨24666201428, -1899286046, -300752826⟩,
  ⟨25065172626, -941398651, -149596760⟩,
  ⟨25024259815, -574066, -195581⟩,
  ⟨24544667699, 943694915, 150379084⟩,
  ⟨23620369440, 1907049683, 304720675⟩,
  ⟨22236094043, 2884176321, 462499957⟩,
  ⟨20367500541, 3840242792, 614982121⟩,
  ⟨17986059262, 4712487799, 769072081⟩,
  ⟨15060439924, 4586726571, 1048481908⟩,
  ⟨12457810071, 4941717427, 253370392⟩,
  ⟨9042923762, 9155280157, 2171290545⟩,
  ⟨6243242732, 12518096475, 4601770462⟩,
  ⟨3977939521, 15065540324, 11158198988⟩,
  ⟨2708072869, 15754851330, 12462023868⟩,
  ⟨1452070900, 26079819159, 13889037641⟩,
  ⟨622316100, 26079819159, 13889037641⟩,
  ⟨207438700, 26079819159, 13889037641⟩,
  ⟨0, 26079819159, 13889037641⟩
]⟩

/-- g2500.txt -/
def g2500 : Table := ⟨2500, [
  ⟨0, -18198696892, -3908754590⟩,
  ⟨272435187, -18198696892, -3908754590⟩,
  ⟨817305561, -18198696892, -3908754590⟩,
  ⟨1907046309, -18198696892, -3908754590⟩,
  ⟨3593919230, -15635074750, -2394738117⟩,
  ⟨5254933804, -14311120553, -2386494740⟩,
  ⟨8248995067, -11501849701, -1727059077⟩,
  ⟨11684633091, -9785079244, -1509447423⟩,
  ⟨15395537973, -7869103005, -1215210691⟩,
  ⟨18365563186, -6436773609, -997461290⟩,
  ⟨20715961632, -5177930608, -803368719⟩,
  ⟨22521404179, -3980740164, -622557988⟩,
  ⟨23829855370, -2874912238, -455425014⟩,
  ⟨24669800484, -1903451502, -300786306⟩,
  ⟨25060201357, -939190182, -149078567⟩,
  ⟨25010699925, 415063, -15194⟩,
  ⟨24523178229, 937529930, 149139343⟩,
  ⟨23591966466, 1934365625, 308868167⟩,
  ⟨22202055350, 2867395225, 459692568⟩,
  ⟨20332690340, 3796950512, 610220964⟩,
  ⟨17954497652, 4634332109, 770563811⟩,
  ⟨15031456646, 4709126950, 1028811887⟩,
  ⟨12434856884, 4735943245, 293054635⟩,
  ⟨9018363720, 7993478310, 2290064244⟩,
  ⟨6217779383, 12077202751, 5591202727⟩,
  ⟨3968642282, 14316634596, 11806462072⟩,
  ⟨2697572288, 14595486207, 12852006608⟩,
  ⟨1464925413, 25583347270, 14663105514⟩,
  ⟨627825177, 25583347270, 14663105514⟩,
  ⟨209275059, 25583347270, 14663105514⟩,
  ⟨0, 25583347270, 14663105514⟩
]⟩

/-- g3000.txt -/
def g3000 : Table := ⟨3000, [
  ⟨0, -18572522658, -3879423206⟩,
  ⟨273996486, -18572522658, -3879423206⟩,
  ⟨821989458, -18572522658, -3879423206⟩,
  ⟨1917975402, -18572522658, -3879423206⟩,
  ⟨3613614821, -15836693243, -2368385474⟩,
  ⟨5281091457, -14589434595, -2337757248⟩,
  ⟨8285307702, -11485051647, -1736122261⟩,
  ⟨11726390883, -9796659582, -1507667766⟩,
  ⟨15439587418, -7892403098, -1220938773⟩,
  ⟨18406766522, -6386377798, -992059992⟩,
  ⟨20752041986, -5101791797, -797133245⟩,
  ⟨22549856619, -3956864570, -620718748⟩,
  ⟨23847900486, -2905757277, -457596685⟩,
  ⟨24677009853, -1903222087, -300896862⟩,
  ⟨25056414471, -943129680, -149604153⟩,
  ⟨24996111240, 369631, -87315⟩,
  ⟨24498482758, 941651156, 149953413⟩,
  ⟨23557945678, 1917842341, 306996753⟩,
  ⟨22159946918, 2828775628, 454782669⟩,
  ⟨20287027586, 3732414956, 602314017⟩,
  ⟨17909571067, 4529033944, 769548402⟩,
  ⟨14985150842, 4709918515, 1038275094⟩,
  ⟨12400600580, 4338658095, 320619321⟩,
  ⟨9007117122, 7989110119, 2305207453⟩,
  ⟨6215415427, 13592982968, 6978380642⟩,
  ⟨3960078076, 15336812699, 13871539959⟩,
  ⟨2690633240, 14790536418, 15124248828⟩,
  ⟨1459915114, 25632336097, 17252219236⟩,
  ⟨625677906, 25632336097, 17252219236⟩,
  ⟨208559302, 25632336097, 17252219236⟩,
  ⟨0, 25632336097, 17252219236⟩
]⟩

/-- g3500.txt -/
def g3500 : Table := ⟨3500, [
  ⟨0, -19090016309, -3866167910⟩,
  ⟨275433481, -19090016309, -3866167910⟩,
  ⟨826300443, -19090016309, -3866167910⟩,
  ⟨1928034367, -19090016309, -3866167910⟩,
  ⟨3631576962, -16176895249, -2347364230⟩,
  ⟨5304937998, -14938824345, -2292168452⟩,
  ⟨8317246007, -11721802036, -1748197177⟩,
  ⟨11763500732, -10003400105, -1509046124⟩,
  ⟨15474979793, -8049778352, -1218934223⟩,
  ⟨18436836240, -6610947875, -1008956506⟩,
  ⟨20774283780, -5278490631, -806438131⟩,
  ⟨22562940696, -4117475786, -626333979⟩,
  ⟨23850470109, -2998644926, -459874858⟩,
  ⟨24671610078, -1889829882, -307010687⟩,
  ⟨25044016895, -912180287, -143766440⟩,
  ⟨24976184605, 658374, -237842⟩,
  ⟨24472460197, 909546791, 144717808⟩,
  ⟨23527001640, 1895361913, 303395284⟩,
  ⟨22125266270, 2792362453, 448184932⟩,
  ⟨20252474266, 3649186884, 598897486⟩,
  ⟨17878929420, 4445615026, 765790293⟩,
  ⟨14958842557, 4691656429, 1040504413⟩,
  ⟨12369607571, 3992050719, 312783191⟩,
  ⟨8991943867, 7708097017, 2552314010⟩,
  ⟨6215348717, 13916878085, 8165220096⟩,
  ⟨3951694515, 15040834176, 15179795246⟩,
  ⟨2684365676, 14270841929, 17041574537⟩,
  ⟨1454993176, 24256116012, 19404437496⟩,
  ⟨623568504, 24256116012, 19404437496⟩,
  ⟨207856168, 24256116012, 19404437496⟩,
  ⟨0, 24256116012, 19404437496⟩
]⟩

/-- g4000.txt -/
def g4000 : Table := ⟨4000, [
  ⟨0, -20072707761, -3493875010⟩,
  ⟨276311692, -20072707761, -3493875010⟩,
  ⟨828935076, -20072707761, -3493875010⟩,
  ⟨1934181844, -20072707761, -3493875010⟩,
  ⟨3648424534, -16178301330, -2295217396⟩,
  ⟨5327986992, -15082311314, -2173020643⟩,
  ⟨8350954789, -11605747574, -1772366531⟩,
  ⟨11803179520, -9893384108, -1500558763⟩,
  ⟨15518088925, -7950142734, -1220802764⟩,
  ⟨18477834907, -6451180519, -998278968⟩,
  ⟨20810751356, -5132529151, -797117470⟩,
  ⟨22592342965, -3994063978, -623561191⟩,
  ⟨23872088139, -2911346518, -456958695⟩,
  ⟨24681586250, -1917414740, -302308636⟩,
  ⟨25040940539, -946328375, -149926647⟩,
  ⟨24961128467, 405145, -180016⟩,
  ⟨24444916362, 944707795, 150646711⟩,
  ⟨23487886676, 1918679649, 307964489⟩,
  ⟨22075622400, 2804402587, 452867950⟩,
  ⟨20195836683, 3596612209, 609135439⟩,
  ⟨17819281918, 4422948993, 768671130⟩,
  ⟨14894773783, 4717191394, 1081321419⟩,
  ⟨12322463862, 3404066011, 276804734⟩,
  ⟨8995337826, 7118687419, 3138831373⟩,
  ⟨6216301420, 12637202321, 8595638546⟩,
  ⟨3941964563, 13057539984, 15806397148⟩,
  ⟨2680030706, 12269143591, 18137111327⟩,
  ⟨1449064323, 22235539313, 20299674502⟩,
  ⟨621027567, 22235539313, 20299674502⟩,
  ⟨207009189, 22235539313, 20299674502⟩,
  ⟨0, 22235539313, 20299674502⟩
]⟩

/-- g4500.txt -/
def g4500 : Table := ⟨4500, [
  ⟨0, -20695333957, -3055809698⟩,
  ⟨276282556, -20695333957, -3055809698⟩,
  ⟨828847668, -20695333957, -3055809698⟩,
  ⟨1933977892, -20695333957, -3055809698⟩,
  ⟨3659408280, -16393492341, -2261226229⟩,
  ⟨5343771784, -15293431195, -2082775132⟩,
  ⟨8376685593, -11749079558, -1816034558⟩,
  ⟨11834476456, -10040597035, -1514614412⟩,
  ⟨15551528879, -7995292696, -1228434018⟩,
  ⟨18507920411, -6466865065, -1002860498⟩,
  ⟨20834572073, -5223122922, -808217803⟩,
  ⟨22609328584, -4049460703, -631924235⟩,
  ⟨23880549987, -2955647212, -464028562⟩,
  ⟨24681991697, -1903645397, -303777158⟩,
  ⟨25033416904, -915405302, -144612620⟩,
  ⟨24945325692, -1002054, -419482⟩,
  ⟨24422272484, 919413518, 146290548⟩,
  ⟨23459476462, 1919284620, 307035492⟩,
  ⟨22043036457, 2766541040, 453304626⟩,
  ⟨20162723595, 3530158395, 612323986⟩,
  ⟨17788227183, 4310153597, 780722033⟩,
  ⟨14868554646, 4880569459, 1039052209⟩,
  ⟨12293624781, 3283488884, 265863724⟩,
  ⟨8978340478, 7417029553, 3139546953⟩,
  ⟨6218720818, 12552331419, 8405863390⟩,
  ⟨3934679217, 12265797160, 15423746996⟩,
  ⟨2671762345, 11402525100, 18007351607⟩,
  ⟨1445476018, 20856846789, 20147097199⟩,
  ⟨619489722, 20856846789, 20147097199⟩,
  ⟨206496574, 20856846789, 20147097199⟩,
  ⟨0, 20856846789, 20147097199⟩
]⟩

/-- g5000.txt -/
def g5000 : Table := ⟨5000, [
  ⟨0, -21269050852, -2704036005⟩,
  ⟨276660026, -21269050852, -2704036005⟩,
  ⟨829980078, -21269050852, -2704036005⟩,
  ⟨1936620182, -21269050852, -2704036005⟩,
  ⟨3671683994, -16469956128, -2215514050⟩,
  ⟨5362165947, -15392902859, -1968992661⟩,
  ⟨8404249189, -11795429331, -1840132613⟩,
  ⟨11870583202, -10031727300, -1489539327⟩,
  ⟨15588130953, -8034751543, -1219503470⟩,
  ⟨18542201296, -6478231205, -991148383⟩,
  ⟨20863044843, -5174836669, -797304847⟩,
  ⟨22629242992, -4007862750, -623678598⟩,
  ⟨23890978168, -2947644645, -461919421⟩,
  ⟨24681677842, -1920430303, -301817244⟩,
  ⟨25021644663, -957855771, -151722490⟩,
  ⟨24922972892, 7500075, 868030⟩,
  ⟨24388890154, 927855471, 148250370⟩,
  ⟨23416310638, 1928354854, 309226956⟩,
  ⟨21990776832, 2766799457, 455093235⟩,
  ⟨20104555540, 3522022786, 610425907⟩,
  ⟨17727356172, 4272805962, 784733632⟩,
  ⟨14806126231, 4770225131, 1063380087⟩,
  ⟨12253933083, 2749321205, 311399081⟩,
  ⟨8974155423, 7113461250, 3161056626⟩,
  ⟨6216485244, 11277966145, 7900620124⟩,
  ⟨3926856932, 10816084603, 14957395115⟩,
  ⟨2664823771, 10178701982, 17975155472⟩,
  ⟨1440293771, 19420170792, 20272188548⟩,
  ⟨617268759, 19420170792, 20272188548⟩,
  ⟨205756253, 19420170792, 20272188548⟩,
  ⟨0, 19420170792, 20272188548⟩
]⟩

/-- g5500.txt -/
def g5500 : Table := ⟨5500, [
  ⟨0, -22246388744, -2407344663⟩,
  ⟨277198940, -22246388744, -2407344663⟩,
  ⟨831596820, -22246388744, -2407344663⟩,
  ⟨1940392580, -22246388744, -2407344663⟩,
  ⟨3684750349, -16661414555, -2220580905⟩,
  ⟨5382356172, -15668612970, -1916201769⟩,
  ⟨8434142471, -11888615340, -1877778773⟩,
  ⟨11906890773, -10126955044, -1488608028⟩,
  ⟨15626193683, -8079710434, -1221650185⟩,
  ⟨18577326475, -6519359860, -993743581⟩,
  ⟨20892824081, -5189001793, -797968841⟩,
  ⟨22651706312, -4012593788, -621784444⟩,
  ⟨23905400301, -2925457116, -456643921⟩,
  ⟨24686919142, -1917908157, -301422627⟩,
  ⟨25018090343, -942979461, -149255970⟩,
  ⟨24910525994, -636948, -419127⟩,
  ⟨24368827638, 945527253, 150932478⟩,
  ⟨23388592242, 1860771441, 299614043⟩,
  ⟨21959950504, 2716899680, 440546990⟩,
  ⟨20072983394, 3518411816, 590330015⟩,
  ⟨17695056128, 4206938542, 779104529⟩,
  ⟨14783962050, 4627683808, 990265006⟩,
  ⟨12227254810, 1975161864, 364854127⟩,
  ⟨8955177383, 6643165425, 2985665188⟩,
  ⟨6202960398, 10731877744, 8134634445⟩,
  ⟨3918810550, 9360243164, 15167259928⟩,
  ⟨2660739498, 8576806087, 18489647258⟩,
  ⟨1435942410, 17767225242, 20212403670⟩,
  ⟨615403890, 17767225242, 20212403670⟩,
  ⟨205134630, 17767225242, 20212403670⟩,
  ⟨0, 17767225242, 20212403670⟩
]⟩

/-- g6000.txt -/
def g6000 : Table := ⟨6000, [
  ⟨0, -23125831805, -2158966046⟩,
  ⟨277345152, -23125831805, -2158966046⟩,
  ⟨832035456, -23125831805, -2158966046⟩,
  ⟨1941416064, -23125831805, -2158966046⟩,
  ⟨3692561111, -16893458515, -2267881079⟩,
  ⟨5397629580, -15881492850, -1934360883⟩,
  ⟨8457155007, -12269287115, -1877411569⟩,
  ⟨11935169231, -10405533897, -1507352526⟩,
  ⟨15651732853, -8304477988, -1233593758⟩,
  ⟨18596437180, -6784633536, -1016276492⟩,
  ⟨20902780852, -5378745958, -813080062⟩,
  ⟨22652442751, -4135609480, -632188398⟩,
  ⟨23895033681, -3038299485, -463730165⟩,
  ⟨24665374714, -1966872339, -305395291⟩,
  ⟨24986438766, -939380350, -149277797⟩,
  ⟨24868454327, 6422700, 1332437⟩,
  ⟨24315773589, 913689550, 143948049⟩,
  ⟨23327486502, 1766029945, 306779010⟩,
  ⟨21894252313, 2620491109, 441705106⟩,
  ⟨20003444678, 3452026505, 588233511⟩,
  ⟨17623801161, 4091351249, 777503350⟩,
  ⟨14716823582, 4352784993, 1045545833⟩,
  ⟨12185522368, 1310215575, 441443176⟩,
  ⟨8953159939, 6071071024, 3017332662⟩,
  ⟨6201766859, 9412465224, 7480964890⟩,
  ⟨3910285161, 8238872757, 14626917117⟩,
  ⟨2654914181, 7456795670, 18126940445⟩,
  ⟨1430779154, 17109529504, 19871778373⟩,
  ⟨613191066, 17109529504, 19871778373⟩,
  ⟨204397022, 17109529504, 19871778373⟩,
  ⟨0, 17109529504, 19871778373⟩
]⟩

/-- g6500.txt -/
def g6500 : Table := ⟨6500, [
  ⟨0, -25175405194, -1925986198⟩,
  ⟨278422671, -25175405194, -1925986198⟩,
  ⟨835268013, -25175405194, -1925986198⟩,
  ⟨1948958697, -25175405194, -1925986198⟩,
  ⟨3700008186, -17747076602, -2055801649⟩,
  ⟨5404582594, -16280554053, -1838464246⟩,
  ⟨8477329748, -11910512567, -1902375403⟩,
  ⟨11964063985, -10214642455, -1475443940⟩,
  ⟨15685937181, -8121092443, -1215776777⟩,
  ⟨18630663295, -6551462089, -990139586⟩,
  ⟨20933725531, -5210273253, -796309654⟩,
  ⟨22676706785, -4003884020, -617514049⟩,
  ⟨23911517009, -2932750602, -456249942⟩,
  ⟨24673489394, -1902287087, -298263774⟩,
  ⟨24983965645, -946096860, -149646375⟩,
  ⟨24856868445, 7156980, 645130⟩,
  ⟨24295778713, 917468940, 147065855⟩,
  ⟨23299332844, 1765688399, 285150448⟩,
  ⟨21864034329, 2588193932, 423865752⟩,
  ⟨19971668801, 3425181812, 574378677⟩,
  ⟨17591310581, 4048884377, 767719838⟩,
  ⟨14695238878, 4078106149, 1001006014⟩,
  ⟨12155110165, 772240782, 431491882⟩,
  ⟨8938689462, 5269800278, 3182815403⟩,
  ⟨6187046491, 8700477680, 7416232336⟩,
  ⟨3902737557, 7693344184, 13924622563⟩,
  ⟨2647570009, 6714309177, 17061313730⟩,
  ⟨1426898585, 16031885414, 18281908522⟩,
  ⟨611527965, 16031885414, 18281908522⟩,
  ⟨203842655, 16031885414, 18281908522⟩,
  ⟨0, 16031885414, 18281908522⟩
]⟩

/-- g7000.txt -/
def g7000 : Table := ⟨7000, [
  ⟨0, -26729058852, -1729838916⟩,
  ⟨279269134, -26729058852, -1729838916⟩,
  ⟨837807402, -26729058852, -1729838916⟩,
  ⟨1954883938, -26729058852, -1729838916⟩,
  ⟨3707288612, -18874026349, -1867111329⟩,
  ⟨5408578814, -17213148491, -1699372351⟩,
  ⟨8484457817, -12241333624, -1874147744⟩,
  ⟨11982751004, -10268584787, -1468884843⟩,
  ⟨15704320980, -8134354499, -1203319850⟩,
  ⟨18647249326, -6614670711, -988480519⟩,
  ⟨20944801535, -5214139036, -787520504⟩,
  ⟨22680668245, -4051611291, -616889687⟩,
  ⟨23907053780, -2951104813, -453450784⟩,
  ⟨24661449990, -1860259568, -291190626⟩,
  ⟨24963963888, -902213894, -143289115⟩,
  ⟨24828369904, 4201947, -153815⟩,
  ⟨24261497907, 885406106, 143904375⟩,
  ⟨23261199640, 1733588750, 279747140⟩,
  ⟨21825143419, 2503025802, 420622467⟩,
  ⟨19936713083, 3392761173, 560219145⟩,
  ⟨17559371706, 4061522731, 764549375⟩,
  ⟨14678679553, 3620262776, 1019224422⟩,
  ⟨12120932113, -177635321, 486329002⟩,
  ⟨8928719525, 3827891459, 3725223668⟩,
  ⟨6171345974, 6390183962, 7307840768⟩,
  ⟨3894366744, 5357201649, 13470864298⟩,
  ⟨2636070939, 4053234041, 16356365228⟩,
  ⟨1422858031, 13235316435, 17055302448⟩,
  ⟨609796299, 13235316435, 17055302448⟩,
  ⟨203265433, 13235316435, 17055302448⟩,
  ⟨0, 13235316435, 17055302448⟩
]⟩

def gTables : List Table := [
  g15, g500, g1000, g1500, g2000, g2500, g3000,
  g3500, g4000, g4500, g5000, g5500, g6000, g6500,
  g7000]

end NoiseStability.Certificates
end


/- Module Jobs -/
section
/-! Exact run list for mark 22, generated by scripts/job_data.py. -/
namespace NoiseStability.Coverage

inductive Kind | k | g deriving DecidableEq
inductive Code | main | kmix | mix | eff | lift | fast | slope deriving DecidableEq

structure Job where
  kind : Kind
  a : Nat
  b : Nat
  first : Nat
  stop : Nat
  prog : Code
  boxes : Nat
  inner : Nat

def jobs : List Job := [
  ⟨.k, 70, 80, 0, 15, .main, 6679, 9251879⟩,
  ⟨.k, 70, 80, 15, 28, .kmix, 6557, 8964088⟩,
  ⟨.k, 80, 90, 0, 28, .main, 12539, 16333787⟩,
  ⟨.k, 90, 100, 0, 28, .main, 12721, 17518617⟩,
  ⟨.k, 100, 110, 0, 28, .main, 13224, 19207805⟩,
  ⟨.k, 110, 120, 0, 28, .main, 9896, 13310136⟩,
  ⟨.k, 120, 130, 0, 28, .main, 13231, 12344251⟩,
  ⟨.k, 130, 140, 0, 28, .main, 8027, 9021897⟩,
  ⟨.k, 140, 150, 0, 28, .main, 7367, 8975112⟩,
  ⟨.k, 150, 160, 0, 28, .main, 8981, 8646173⟩,
  ⟨.k, 160, 170, 0, 28, .main, 7880, 7265380⟩,
  ⟨.k, 170, 180, 0, 28, .main, 7730, 7532946⟩,
  ⟨.k, 180, 190, 0, 28, .main, 20595, 15287038⟩,
  ⟨.k, 190, 200, 0, 28, .main, 13518, 9279765⟩,
  ⟨.k, 200, 210, 0, 28, .main, 5926, 5892275⟩,
  ⟨.k, 210, 220, 0, 28, .main, 5664, 5859361⟩,
  ⟨.k, 220, 230, 0, 28, .main, 5772, 5907797⟩,
  ⟨.k, 230, 240, 0, 28, .main, 7055, 5969102⟩,
  ⟨.k, 240, 250, 0, 28, .main, 4726, 4894727⟩,
  ⟨.k, 250, 260, 0, 28, .main, 3602, 4026143⟩,
  ⟨.k, 260, 270, 0, 28, .main, 3557, 4132679⟩,
  ⟨.k, 270, 280, 0, 28, .main, 3277, 3952149⟩,
  ⟨.k, 280, 290, 0, 28, .main, 5554, 6036954⟩,
  ⟨.k, 290, 300, 0, 28, .main, 4804, 5199809⟩,
  ⟨.k, 300, 310, 0, 28, .main, 4304, 4810649⟩,
  ⟨.k, 310, 320, 0, 28, .main, 3568, 4304644⟩,
  ⟨.k, 320, 325, 0, 28, .main, 2442, 3070823⟩,
  ⟨.g, 15, 500, 0, 14, .fast, 135008, 111693151⟩,
  ⟨.g, 15, 500, 14, 17, .fast, 200684, 182918058⟩,
  ⟨.g, 15, 500, 17, 28, .eff, 42214, 180784012⟩,
  ⟨.g, 500, 1000, 0, 16, .fast, 214667, 121429655⟩,
  ⟨.g, 500, 1000, 16, 20, .eff, 33225, 98231110⟩,
  ⟨.g, 500, 1000, 20, 28, .lift, 71834, 93479695⟩,
  ⟨.g, 1000, 1500, 0, 20, .eff, 59196, 140385028⟩,
  ⟨.g, 1000, 1500, 20, 28, .lift, 9612, 38013692⟩,
  ⟨.g, 1500, 2000, 0, 21, .eff, 67106, 122869389⟩,
  ⟨.g, 1500, 2000, 21, 28, .lift, 5888, 15557097⟩,
  ⟨.g, 2000, 2500, 0, 17, .fast, 27758, 32325545⟩,
  ⟨.g, 2000, 2500, 17, 20, .slope, 6647, 19706727⟩,
  ⟨.g, 2000, 2500, 20, 28, .eff, 15073, 17060234⟩,
  ⟨.g, 2500, 3000, 0, 17, .fast, 21015, 27282353⟩,
  ⟨.g, 2500, 3000, 17, 20, .fast, 8621, 13337019⟩,
  ⟨.g, 2500, 3000, 20, 28, .lift, 3360, 8676364⟩,
  ⟨.g, 3000, 3500, 0, 23, .mix, 84252, 70167393⟩,
  ⟨.g, 3000, 3500, 23, 28, .lift, 2688, 8666575⟩,
  ⟨.g, 3500, 4000, 0, 21, .mix, 113002, 104510858⟩,
  ⟨.g, 3500, 4000, 21, 28, .lift, 3114, 7629085⟩,
  ⟨.g, 4000, 4500, 0, 28, .mix, 78109, 68105297⟩,
  ⟨.g, 4500, 5000, 0, 28, .mix, 78959, 62287714⟩,
  ⟨.g, 5000, 5500, 0, 28, .mix, 70701, 57806937⟩,
  ⟨.g, 5500, 6000, 0, 21, .mix, 24213, 35306961⟩,
  ⟨.g, 5500, 6000, 21, 28, .lift, 2066, 5098769⟩,
  ⟨.g, 6000, 6500, 0, 21, .mix, 56765, 122989843⟩,
  ⟨.g, 6000, 6500, 21, 28, .lift, 2975, 6750845⟩,
  ⟨.g, 6500, 7000, 0, 21, .mix, 54955, 48916968⟩,
  ⟨.g, 6500, 7000, 21, 28, .lift, 3056, 6752556⟩]

end NoiseStability.Coverage
end


/- Module MidQuartic -/
section
/-!
# Section 4.1, the quartic lower bound on the cost of mixing

`mid_quartic` proves the displayed gain inequality for any of the five
coefficient rows of the manuscript. `exists_mid_quartic` supplies a single
row for all section pairs at the given correlation.

We compare the residual at v with v³ times its value at 1. This eliminates
the cubic term directly and treats v = 0 without a limiting argument.
-/

noncomputable section
namespace NoiseStability.MidQuartic

set_option maxHeartbeats 1500000

def H (ρ y z : ℝ) : ℝ :=
  (Real.sqrt (y^2 + z^2 + 2*ρ*y*z) + Real.sqrt (y^2 + z^2 - 2*ρ*y*z)) / 2

def height (ρ : ℝ) : ℝ := Real.sqrt (1 + Real.sqrt (1-ρ^2)) - 1

/-- For h = height ρ this is (1-ρ²)/2. -/
def p (h : ℝ) : ℝ := (h*(2+h))^2 / 2

/-- Both choices at every common endpoint are permitted. -/
def Row (h c e : ℝ) : Prop :=
  (1845/10000 ≤ h ∧ h ≤ 198/1000 ∧ c = p h ∧ e = 64/1000) ∨
  (198/1000 ≤ h ∧ h ≤ 266/1000 ∧ c = p h ∧ e = 72/1000) ∨
  (266/1000 ≤ h ∧ h ≤ 358/1000 ∧ c = p h ∧ e = h-c) ∨
  (358/1000 ≤ h ∧ h ≤ 360/1000 ∧ c = h-18/10000 ∧ e = h-c) ∨
  (360/1000 ≤ h ∧ h ≤ 3661/10000 ∧ c = h-1/100000 ∧ e = h-c)

structure Conditions (h c e : ℝ) : Prop where
  c_nonneg : 0 ≤ c
  e_nonneg : 0 ≤ e
  sum_le : c + e ≤ h
  lin : c ≤ p h
  quad : 5*c^2 - 2*c + 2*e ≤ 0
  either : 1/6 ≤ c ∨ 1/36 ≤ e

theorem height_eq {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    2 * p (height ρ) = 1-ρ^2 ∧ 0 ≤ height ρ := by
  have h0 : 0 ≤ 1 - ρ^2 := by nlinarith
  have h1 := Real.sq_sqrt h0
  have h2 := Real.sq_sqrt (show 0 ≤ 1 + Real.sqrt (1-ρ^2) by positivity)
  have hs : height ρ * (2+height ρ) = Real.sqrt (1-ρ^2) := by
    unfold height
    linarith only [h2]
  constructor
  · unfold p
    rw [hs,h1]
    ring
  · unfold height
    have hr := Real.sqrt_le_sqrt (show 1 ≤ 1 + Real.sqrt (1-ρ^2) from
      le_add_of_nonneg_right (Real.sqrt_nonneg _))
    rw [Real.sqrt_one] at hr
    exact sub_nonneg.mpr hr

theorem p_mono {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : p x ≤ p y := by
  have hxy := mul_le_mul hy (show 2+x ≤ 2+y by linarith) (by positivity : 0 ≤ 2+x)
    (hx.trans hy)
  unfold p
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hxy 2) (by norm_num)

/-- A secant lower bound for the polynomial p. -/
theorem slope {x y d : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hd : d ≤ x * (2+x) * (2+2*x)) :
    d * (y-x) ≤ p y - p x := by
  have h₁ := mul_le_mul hxy (show 2+x ≤ 2+y by linarith) (by positivity : 0 ≤ 2+x)
    (hx.trans hxy)
  have h₂ : x*(2+x) ≤ (x*(2+x) + y*(2+y))/2 := by linarith
  have h₃ : 2+2*x ≤ 2+x+y := by linarith
  have h₄ : 0 ≤ (x*(2+x) + y*(2+y))/2 :=
    le_trans (by positivity : 0 ≤ x*(2+x)) h₂
  have h₅ := hd.trans (mul_le_mul h₂ h₃ (by positivity) h₄)
  convert mul_le_mul_of_nonneg_right h₅ (sub_nonneg.mpr hxy) using 1
  unfold p
  ring

theorem margin_decreasing {x y : ℝ} (hx : 198/1000 ≤ x) (hxy : x ≤ y) :
    y - p y ≤ x - p x := by
  have h0 : 0 ≤ x := by linarith
  have ha : (198:ℝ)/1000*(2+198/1000) ≤ x*(2+x) :=
    mul_le_mul hx (by linarith) (by norm_num) h0
  have hb : (198:ℝ)/1000*(2+198/1000)*(2+2*(198/1000)) ≤ x*(2+x)*(2+2*x) :=
    mul_le_mul ha (by linarith) (by norm_num) (by positivity)
  have ht := slope h0 hxy (show 1 ≤ x*(2+x)*(2+2*x) by linarith)
  linarith only [ht]

theorem row_exists {h : ℝ} (hl : 1845/10000 ≤ h) (hu : h ≤ 3661/10000) :
    ∃ c e, Row h c e := by
  rcases le_total h (198/1000) with h₁|h₁
  · exact ⟨_,_,Or.inl ⟨hl,h₁,rfl,rfl⟩⟩
  rcases le_total h (266/1000) with h₂|h₂
  · exact ⟨_,_,Or.inr (Or.inl ⟨h₁,h₂,rfl,rfl⟩)⟩
  rcases le_total h (358/1000) with h₃|h₃
  · exact ⟨_,_,Or.inr (Or.inr (Or.inl ⟨h₂,h₃,rfl,rfl⟩))⟩
  rcases le_total h (360/1000) with h₄|h₄
  · exact ⟨_,_,Or.inr (Or.inr (Or.inr (Or.inl ⟨h₃,h₄,rfl,rfl⟩)))⟩
  · exact ⟨_,_,Or.inr (Or.inr (Or.inr (Or.inr ⟨h₄,hu,rfl,rfl⟩)))⟩

theorem height_range {ρ : ℝ} (hl : 1/2 ≤ ρ) (hu : ρ ≤ 183/200) :
    1845/10000 ≤ height ρ ∧ height ρ ≤ 3661/10000 := by
  obtain ⟨he,h0⟩ := height_eq (by linarith : 0 ≤ ρ) (by linarith : ρ ≤ 1)
  constructor
  · by_contra! h
    have h₁ := p_mono h0 h.le
    have h₂ : p (1845/10000) < (1-(183/200)^2)/2 := by norm_num [p]
    have hprod := mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ 183/200 + ρ by linarith)
    linarith only [he,h₁,h₂,hprod]
  · by_contra! h
    have h₁ := p_mono (by norm_num : (0:ℝ) ≤ 3661/10000) h.le
    have h₂ : (1-(1/2)^2)/2 < p (3661/10000) := by norm_num [p]
    have hprod := mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ ρ + 1/2 by linarith)
    linarith only [he,h₁,h₂,hprod]

private theorem final_rows {h e : ℝ} (hl : 358/1000 ≤ h) (hu : h ≤ 3661/10000)
    (he : 0 ≤ e) (he' : e ≤ 18/10000) (hp : h - p h ≤ e) :
    Conditions h (h-e) e := by
  have hc : 35/100 ≤ h-e := by linarith
  have hc' : h-e ≤ 367/1000 := by linarith
  refine ⟨by linarith, he, by linarith, by linarith, ?_, Or.inl (by linarith)⟩
  have hsq := mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hc)
  linarith only [hc,hc',he',hsq]

theorem row_conditions {h c e : ℝ} (hr : Row h c e) : Conditions h c e := by
  rcases hr with ⟨hl,hu,rfl,rfl⟩ | ⟨hl,hu,rfl,rfl⟩ | ⟨hl,hu,rfl,rfl⟩ |
    ⟨hl,hu,rfl,rfl⟩ | ⟨hl,hu,rfl,rfl⟩
  · have h₁ : 812/10000 ≤ p h :=
      le_trans (by norm_num [p]) (p_mono (by norm_num : (0:ℝ) ≤ 1845/10000) hl)
    have h₂ : p h ≤ 948/10000 :=
      le_trans (p_mono (by linarith) hu) (by norm_num [p])
    refine ⟨by linarith, by norm_num, by linarith, le_rfl, ?_, Or.inr (by norm_num)⟩
    linarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  · have h₁ : 947/10000 ≤ p h :=
      le_trans (by norm_num [p]) (p_mono (by norm_num : (0:ℝ) ≤ 198/1000) hl)
    have h₂ : p h ≤ 182/1000 :=
      le_trans (p_mono (by linarith) hu) (by norm_num [p])
    have hm := margin_decreasing hl hu
    have ht : 72/1000 ≤ 266/1000 - p (266/1000) := by norm_num [p]
    refine ⟨by linarith, by norm_num, by linarith, le_rfl, ?_, Or.inr (by norm_num)⟩
    linarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  · have h₁ : 181/1000 ≤ p h :=
      le_trans (by norm_num [p]) (p_mono (by norm_num : (0:ℝ) ≤ 266/1000) hl)
    have h₂ : p h ≤ 357/1000 :=
      le_trans (p_mono (by linarith) hu) (by norm_num [p])
    have hm := margin_decreasing (by linarith : 198/1000 ≤ h) hu
    have ht : 0 ≤ 358/1000 - p (358/1000) := by norm_num [p]
    have hs := slope (by norm_num : (0:ℝ) ≤ 266/1000) hl
      (show 3/2 ≤ (266/1000:ℝ)*(2+266/1000)*(2+2*(266/1000)) by norm_num)
    have hp : 181/1000 ≤ p (266/1000) := by norm_num [p]
    refine ⟨by linarith, by linarith, by linarith, le_rfl, ?_, Or.inl (by linarith)⟩
    linarith only [h₁,h₂,hs,hp,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  · have hm := margin_decreasing (by norm_num : (198:ℝ)/1000 ≤ 358/1000) hl
    have ht : 358/1000 - p (358/1000) ≤ 18/10000 := by norm_num [p]
    rw [show h-(h-18/10000) = (18:ℝ)/10000 by ring]
    exact final_rows hl (by linarith) (by norm_num) le_rfl (hm.trans ht)
  · have hm := margin_decreasing (by norm_num : (198:ℝ)/1000 ≤ 360/1000) hl
    have ht : 360/1000 - p (360/1000) ≤ 1/100000 := by norm_num [p]
    rw [show h-(h-1/100000) = (1:ℝ)/100000 by ring]
    exact final_rows (by linarith) hu (by norm_num) (by norm_num) (hm.trans ht)

def P (c e v : ℝ) : ℝ :=
  ((1+c*v+e*v^2)^2 - 1) * ((1+c*v+e*v^2)^2 - v)

/-- The two coefficients of degrees 4 and 5 are grouped together. -/
theorem residual {h c e v : ℝ} (hr : Conditions h c e)
    (hv : 0 ≤ v) (hv' : v ≤ 1) : P c e v ≤ 2 * p h * v := by
  obtain ⟨hc,he,hce,hl,hq,hor⟩ := hr
  have h1 : P c e 1 ≤ 2 * p h := by
    have hd : 0 ≤ (1+c+e)^2 - 1 := by nlinarith
    have hu : (1+c+e)^2 - 1 ≤ h*(2+h) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hce)
        (show 0 ≤ 2+h+c+e by linarith)]
    unfold P p
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg (hd.trans hu) hd)]
  have ht : 0 ≤ 12*c^2 - 2*c + (4-v)*e := by
    rcases hor with ha|ha
    · have hh : 0 ≤ 4-v := by linarith
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha) hc, mul_nonneg hh he]
    · linarith only [sq_nonneg (12*c-1),ha,mul_nonneg (sub_nonneg.mpr hv') he]
  let A := c^4 + (12*c^2 - 2*c + (4-v)*e)*e + (1+v)*(12*c*e^2 + 4*c^3*e)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ 2*p h - 2*c := by linarith
  have hC : 0 ≤ 2*c - 5*c^2 - 2*e := by linarith
  have hD : 0 ≤ 2*p h - P c e 1 := sub_nonneg.mpr h1
  have hE : 0 ≤ 1-v := sub_nonneg.mpr hv'
  apply sub_nonneg.mp
  rw [show 2*p h*v - P c e v =
      v^3*(2*p h - P c e 1) + (1-v)*(
        (2*p h-2*c)*v*(1+v) + (2*c-5*c^2-2*e)*v^2 +
        v^3*(A + (1+v+v^2)*(6*c^2*e^2+4*e^3) +
          (1+v+v^2+v^3)*(4*c*e^3) +
          (1+v+v^2+v^3+v^4)*e^4)) by unfold P A; ring]
  positivity

/-- The quadratic satisfied by H² and the choice of the larger root. -/
theorem root_data {ρ y z : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hz : 0 ≤ z) (hyz : z ≤ y) :
    (H ρ y z ^ 2 - y^2) * (H ρ y z ^ 2 - z^2) = (1-ρ^2)*y^2*z^2 ∧
    y^2+z^2 ≤ 2 * H ρ y z ^ 2 := by
  have hy := hz.trans hyz
  let a := Real.sqrt (y^2 + z^2 + 2*ρ*y*z)
  let b := Real.sqrt (y^2 + z^2 - 2*ρ*y*z)
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have b0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha : a^2 = y^2 + z^2 + 2*ρ*y*z := Real.sq_sqrt (by positivity)
  have hb : b^2 = y^2 + z^2 - 2*ρ*y*z := Real.sq_sqrt (by
    linarith only [sq_nonneg (y-z),
      mul_nonneg (sub_nonneg.mpr hρ') (mul_nonneg hy hz)])
  have hH : H ρ y z ^ 2 = (y^2+z^2+a*b)/2 := by
    change ((a+b)/2)^2 = _
    linarith only [ha,hb]
  rw [hH]
  constructor
  · have hm : a^2*b^2 = (y^2+z^2+2*ρ*y*z)*(y^2+z^2-2*ρ*y*z) := by rw [ha,hb]
    linarith only [hm]
  · linarith only [mul_nonneg a0 b0]

/-- The rational expression is set to zero at y = z = 0 by the field
convention for division in Lean. -/
theorem mid_quartic {ρ c e y z : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hr : Row (height ρ) c e) (hz : 0 ≤ z) (hyz : z ≤ y) :
    y + c*z^2/y + e*z^4/y^3 ≤ H ρ y z := by
  obtain ⟨hroot,hlarge⟩ := root_data hρ hρ' hz hyz
  have hpos : 0 ≤ H ρ y z := by unfold H; positivity
  rcases (hz.trans hyz).eq_or_lt with h | hy
  · rw [← h] at hpos ⊢
    simpa using hpos
  let v := z^2/y^2
  have hv : 0 ≤ v := by unfold v; positivity
  have hv' : v ≤ 1 := (div_le_one (by positivity : 0 < y^2)).mpr
    (pow_le_pow_left₀ hz hyz 2)
  have hp := residual (row_conditions hr) hv hv'
  rw [(height_eq hρ hρ').1] at hp
  let u := y + c*z^2/y + e*z^4/y^3
  have ht : (u^2 - y^2) * (u^2 - z^2) ≤ (1-ρ^2)*y^2*z^2 := by
    convert mul_le_mul_of_nonneg_left hp (pow_nonneg hy.le 4) using 1
    · unfold u P v
      field_simp [hy.ne']
      ring
    · unfold v
      field_simp [hy.ne']
      ring
  change u ≤ H ρ y z
  by_contra! hu
  have hu' : 0 < u^2 - H ρ y z ^ 2 := by
    linarith only [mul_pos (sub_pos.mpr hu) (show 0 < u + H ρ y z by linarith)]
  have hbig : 0 < u^2 + H ρ y z ^ 2 - y^2 - z^2 := by linarith only [hu',hlarge]
  linarith only [ht,hroot,mul_pos hu' hbig]

/-- The same coefficients work for every pair, including the endpoints
of the full correlation range of Theorem 4. -/
theorem exists_mid_quartic {ρ : ℝ} (hl : 1/2 ≤ ρ) (hu : ρ ≤ 183/200) :
    ∃ c e, Row (height ρ) c e ∧ ∀ y z : ℝ, 0 ≤ z → z ≤ y →
      y + c*z^2/y + e*z^4/y^3 ≤ H ρ y z := by
  obtain ⟨h₁,h₂⟩ := height_range hl hu
  obtain ⟨c,e,hr⟩ := row_exists h₁ h₂
  exact ⟨c,e,hr,fun _ _ hz hyz => mid_quartic (by linarith) (by linarith) hr hz hyz⟩

end NoiseStability.MidQuartic
end
end


/- Module Pair -/
section
/-!
# The two-point estimate for removals (Section 6.1)

The proof normalizes the square roots by their maximum.  With the notation of
the paper, set `t = U * V`.  The identities
`t² - r² = σ² (1-r²)²` and `d (2 + 2r + d) = 2 (t-r)` suffice at both
endpoints of the concave quadratic.  In particular the elementary bound
`t - r ≤ σ (1-r²)` replaces a convexity argument for the function of `r`.
The proof never divides by `d`, so it includes zero gain.
-/

noncomputable section

namespace NoiseStability.Pair

def H (u : ℝ) : ℝ := 2 * (Real.sqrt (1 - u) - (1 - u))

def W (u : ℝ) : ℝ := (1 - Real.sqrt (1 - u)) ^ 2

def S (u v : ℝ) : ℝ := (H u + H v) / 2

def D (p u v : ℝ) : ℝ :=
  (H ((1 - p) * u + p * v) + H (p * u + (1 - p) * v)) / 2 - S u v

def sigma (p : ℝ) : ℝ := Real.sqrt (p * (1 - p))

theorem W_eq {u : ℝ} (hu : u ≤ 1) : W u = u - H u := by
  unfold W H
  linarith only [Real.sq_sqrt (sub_nonneg.mpr hu)]

theorem S_comm (u v : ℝ) : S u v = S v u := by
  unfold S
  rw [add_comm (H u)]

theorem D_comm (p u v : ℝ) : D p u v = D p v u := by
  unfold D
  rw [S_comm u v, add_comm ((1 - p) * u), add_comm (p * u)]
  ring

private lemma sq_order {x y : ℝ} (hy : 0 ≤ y) (hs : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra h
  have hlt : y < x := lt_of_not_ge h
  have hp : 0 < x + y := by linarith only [hy, hlt]
  linarith only [hs, mul_pos (sub_pos.mpr hlt) hp]

/-- Difference between the two sides after scaling out the larger root. -/
def residual (r σ d a : ℝ) : ℝ :=
  d * (2 * (1 + r) - 2 * a * (1 + r ^ 2) + (1 + σ) * d) -
    σ ^ 2 * (1 - r) ^ 2 * (2 - a * (1 + r)) ^ 2

private lemma at_zero {r σ t d : ℝ} (hr : 0 ≤ r) (hσ : 0 ≤ σ)
    (hlt : r ≤ t) (hut : 2 * t ≤ 1 + r ^ 2)
    (ht : t ^ 2 - r ^ 2 = σ ^ 2 * (1 - r ^ 2) ^ 2)
    (hd : d * (2 + 2 * r + d) = 2 * (t - r)) :
    0 ≤ residual r σ d 0 := by
  have h : 4 * σ ^ 2 * (1 - r) ^ 2 ≤ 2 * (t - r) := by
    apply le_of_mul_le_mul_left _ (show 0 < (1 + r) ^ 2 by positivity)
    calc
      (1 + r) ^ 2 * (4 * σ ^ 2 * (1 - r) ^ 2)
          = 4 * (σ ^ 2 * (1 - r ^ 2) ^ 2) := by ring
      _ = 4 * (t ^ 2 - r ^ 2) := by rw [ht]
      _ = (2 * (t - r)) * (2 * (t + r)) := by ring
      _ ≤ (2 * (t - r)) * (1 + r) ^ 2 :=
        mul_le_mul_of_nonneg_left (by linarith only [hut])
          (mul_nonneg (by norm_num) (sub_nonneg.mpr hlt))
      _ = (1 + r) ^ 2 * (2 * (t - r)) := mul_comm _ _
  unfold residual
  linarith only [hd, h, mul_nonneg hσ (sq_nonneg d)]

private lemma upper_d {r σ t d : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hσ : 0 ≤ σ) (hlt : r ≤ t)
    (ht : t ^ 2 - r ^ 2 = σ ^ 2 * (1 - r ^ 2) ^ 2)
    (hd : d * (2 + 2 * r + d) = 2 * (t - r)) :
    (1 - r) ^ 2 * ((2 + 2 * r) * d + d ^ 2 / 2) ≤ 2 * σ * (1 + r) ^ 2 := by
  have hr2 : 0 ≤ 1 - r ^ 2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ 1 + r by positivity)]
  have hdiff : t - r ≤ σ * (1 - r ^ 2) := by
    apply sq_order (mul_nonneg hσ hr2)
    rw [mul_pow, ← ht]
    linarith only [mul_nonneg hr (sub_nonneg.mpr hlt)]
  have htσ : t - r ≤ σ := by
    linarith only [hdiff, mul_nonneg hσ (sq_nonneg r)]
  have hb : (2 + 2 * r) * d + d ^ 2 / 2 ≤ 2 * σ := by
    linarith only [hd, htσ, sq_nonneg d]
  calc
    _ ≤ (1 - r) ^ 2 * (2 * σ) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = 2 * σ * (1 - r) ^ 2 := mul_comm _ _
    _ ≤ 2 * σ * (1 + r) ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [hr]) (by positivity)

set_option maxHeartbeats 600000 in
private lemma at_one {r σ t d : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hσ : 0 ≤ σ) (hlt : r ≤ t) (hd0 : 0 ≤ d)
    (ht : t ^ 2 - r ^ 2 = σ ^ 2 * (1 - r ^ 2) ^ 2)
    (hd : d * (2 + 2 * r + d) = 2 * (t - r)) :
    0 ≤ residual r σ d 1 := by
  have h1 : 0 ≤ 1 - r ^ 2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ 1 + r by positivity)]
  have h2 : 0 ≤ 1 + 5 * r - r ^ 2 - r ^ 3 := by
    linarith only [h1, mul_nonneg hr h1, hr]
  have h3 := sub_nonneg.mpr (upper_d hr hr' hσ hlt ht hd)
  have he : t + r = 2 * r + (1 + r) * d + d ^ 2 / 2 := by
    linarith only [hd]
  have hmid : (1 - r) ^ 2 * (2 + 2 * r + d) * (t + r) ≤
      2 * (1 + r) ^ 2 * (2 * r * (1 - r) + (1 + σ) * d) := by
    apply sub_nonneg.mp
    rw [he]
    calc
      0 ≤ 8 * r ^ 2 * (1 - r ^ 2) + 2 * r * d * (1 + 5 * r - r ^ 2 - r ^ 3)
          + d * (2 * σ * (1 + r) ^ 2 - (1 - r) ^ 2 * ((2 + 2 * r) * d + d ^ 2 / 2)) :=
        add_nonneg
          (add_nonneg (mul_nonneg (by positivity) h1) (mul_nonneg (by positivity) h2))
          (mul_nonneg hd0 h3)
      _ = _ := by ring
  unfold residual
  apply sub_nonneg.mpr
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (1 + r) ^ 2 by positivity)
  calc
    _ = 2 * (σ ^ 2 * (1 - r ^ 2) ^ 2) * (1 - r) ^ 2 := by ring
    _ = 2 * (t ^ 2 - r ^ 2) * (1 - r) ^ 2 := by rw [ht]
    _ = 2 * (t - r) * (1 - r) ^ 2 * (t + r) := by ring
    _ = d * ((1 - r) ^ 2 * (2 + 2 * r + d) * (t + r)) := by rw [← hd]; ring
    _ ≤ d * (2 * (1 + r) ^ 2 * (2 * r * (1 - r) + (1 + σ) * d)) :=
      mul_le_mul_of_nonneg_left hmid hd0
    _ = _ := by ring

/-- Both endpoint estimates imply the comparison for every admissible scale. -/
theorem normalized {r σ t d a : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hσ : 0 ≤ σ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (ht0 : 0 ≤ t) (hut : 2 * t ≤ 1 + r ^ 2)
    (ht : t ^ 2 - r ^ 2 = σ ^ 2 * (1 - r ^ 2) ^ 2)
    (hd : d * (2 + 2 * r + d) = 2 * (t - r)) (hd' : 0 < 2 + 2 * r + d) :
    0 ≤ d ∧ 0 ≤ residual r σ d a := by
  have hlt : r ≤ t := by
    apply sq_order ht0
    apply sub_nonneg.mp
    rw [ht]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hd0 : 0 ≤ d := by
    apply le_of_mul_le_mul_right _ hd'
    rw [zero_mul, hd]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hlt)
  have h0 := at_zero hr hσ hlt hut ht hd
  have h1 := at_one hr hr' hσ hlt hd0 ht hd
  refine ⟨hd0, ?_⟩
  have hconc : residual r σ d a =
      (1 - a) * residual r σ d 0 + a * residual r σ d 1 +
      a * (1 - a) * (σ * (1 - r) * (1 + r)) ^ 2 := by
    unfold residual
    ring
  rw [hconc]
  exact add_nonneg
    (add_nonneg (mul_nonneg (sub_nonneg.mpr ha') h0) (mul_nonneg ha h1))
    (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha')) (sq_nonneg _))

/-- The product of the two normalized square roots gives the scalar parameter. -/
private lemma compare_roots {p r a U V : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hu2 : U ^ 2 = 1 - p + p * r ^ 2) (hv2 : V ^ 2 = p + (1 - p) * r ^ 2) :
    0 ≤ U + V - 1 - r ∧ 0 ≤ residual r (sigma p) (U + V - 1 - r) a := by
  have hs : sigma p ^ 2 = p * (1 - p) :=
    Real.sq_sqrt (mul_nonneg hp (sub_nonneg.mpr hp'))
  apply normalized (σ := sigma p) (t := U * V) hr hr' (Real.sqrt_nonneg _) ha ha' (mul_nonneg hu hv)
  · linarith only [hu2, hv2, sq_nonneg (U - V)]
  · rw [mul_pow, hu2, hv2, hs]
    ring
  · linarith only [hu2, hv2]
  · linarith only [hu, hv, hr]

set_option maxHeartbeats 800000 in
/-- The estimate with the larger square root in the first position. -/
private lemma ordered {p u v : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) :
    0 ≤ D p u v ∧
      sigma p ^ 2 * (W v - W u) ^ 2 ≤ D p u v * (2 * S u v + (1 + sigma p) * D p u v) := by
  rcases lt_or_eq_of_le (huv.trans hv) with hu' | hu'
  · let a := Real.sqrt (1 - u)
    let b := Real.sqrt (1 - v)
    let X := Real.sqrt (1 - ((1 - p) * u + p * v))
    let Y := Real.sqrt (1 - (p * u + (1 - p) * v))
    let r := b / a
    let U := X / a
    let V := Y / a
    let d := U + V - 1 - r
    have ha : 0 < a := Real.sqrt_pos.2 (sub_pos.mpr hu')
    have ha2 : a ^ 2 = 1 - u := Real.sq_sqrt (sub_nonneg.mpr hu'.le)
    have hb2 : b ^ 2 = 1 - v := Real.sq_sqrt (sub_nonneg.mpr hv)
    have ha' : a ≤ 1 := sq_order (by norm_num) (by linarith only [ha2, hu])
    have hb : b ≤ a := sq_order ha.le (by linarith only [ha2, hb2, huv])
    have hr : 0 ≤ r := div_nonneg (Real.sqrt_nonneg _) ha.le
    have hr' : r ≤ 1 := (div_le_iff₀ ha).mpr (by simpa only [one_mul] using hb)
    have hU : 0 ≤ U := div_nonneg (Real.sqrt_nonneg _) ha.le
    have hV : 0 ≤ V := div_nonneg (Real.sqrt_nonneg _) ha.le
    have har : a * r = b := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ ha.ne'
    have haU : a * U = X := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ ha.ne'
    have haV : a * V = Y := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ ha.ne'
    have har2 : a ^ 2 * r ^ 2 = 1 - v := by rw [← mul_pow, har, hb2]
    have hx2 : X ^ 2 = 1 - ((1 - p) * u + p * v) := by
      apply Real.sq_sqrt
      linarith only [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hu'.le),
        mul_nonneg hp (sub_nonneg.mpr hv)]
    have hy2 : Y ^ 2 = 1 - (p * u + (1 - p) * v) := by
      apply Real.sq_sqrt
      linarith only [mul_nonneg hp (sub_nonneg.mpr hu'.le),
        mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hv)]
    have hU2 : U ^ 2 = 1 - p + p * r ^ 2 := by
      apply mul_left_cancel₀ (pow_pos ha 2).ne'
      calc
        a ^ 2 * U ^ 2 = 1 - ((1 - p) * u + p * v) := by rw [← mul_pow, haU, hx2]
        _ = (1 - p) * a ^ 2 + p * (a ^ 2 * r ^ 2) := by rw [har2, ha2]; ring
        _ = _ := by ring
    have hV2 : V ^ 2 = p + (1 - p) * r ^ 2 := by
      apply mul_left_cancel₀ (pow_pos ha 2).ne'
      calc
        a ^ 2 * V ^ 2 = 1 - (p * u + (1 - p) * v) := by rw [← mul_pow, haV, hy2]
        _ = p * a ^ 2 + (1 - p) * (a ^ 2 * r ^ 2) := by rw [har2, ha2]; ring
        _ = _ := by ring
    have result : 0 ≤ d ∧ 0 ≤ residual r (sigma p) d a :=
      compare_roots hp hp' hr hr' ha.le ha' hU hV hU2 hV2
    have hs : S u v = a * (1 + r) - a ^ 2 * (1 + r ^ 2) := by
      change (2 * (a - (1 - u)) + 2 * (b - (1 - v))) / 2 = _
      rw [← ha2, ← hb2, ← har]
      ring
    have hD : D p u v = a * d := by
      calc
        D p u v = X + Y - a - b := by
          unfold D S H
          dsimp [X, Y, a, b]
          ring
        _ = a * d := by
          rw [← haU, ← haV, ← har]
          dsimp [d]
          ring
    have hw : W v - W u = a * (1 - r) * (2 - a * (1 + r)) := by
      change (1 - b) ^ 2 - (1 - a) ^ 2 = _
      rw [← har]
      ring
    rw [hD, hs, hw]
    refine ⟨mul_nonneg ha.le result.1, ?_⟩
    apply sub_nonneg.mp
    calc
      0 ≤ a ^ 2 * residual r (sigma p) d a := mul_nonneg (sq_nonneg _) result.2
      _ = _ := by unfold residual; ring
  · have hv' : v = 1 := le_antisymm hv (hu' ▸ huv)
    subst u
    subst v
    have hd : D p 1 1 = 0 := by
      unfold D S
      rw [show (1 - p) * 1 + p * 1 = 1 by ring, show p * 1 + (1 - p) * 1 = 1 by ring]
      ring
    simp [hd]

/-- Section 6, Lemma 2. Symmetry also covers all crossover probabilities up to one. -/
theorem pair {p u v : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    0 ≤ D p u v ∧
      sigma p ^ 2 * (W v - W u) ^ 2 ≤ D p u v * (2 * S u v + (1 + sigma p) * D p u v) := by
  rcases le_total u v with h | h
  · exact ordered hp hp' hu hv' h
  · have hx := ordered hp hp' hv hu' h
    rw [D_comm p v u, S_comm v u, show (W u - W v) ^ 2 = (W v - W u) ^ 2 by ring] at hx
    exact hx

/-- The weaker, simpler version used for the upper-tail profile. -/
theorem pair_basic {p u v : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    sigma p ^ 2 / 2 * (W v - W u) ^ 2 ≤ D p u v * (S u v + D p u v) := by
  have hσ : sigma p ≤ 1 := by
    apply sq_order (by norm_num)
    unfold sigma
    rw [Real.sq_sqrt (mul_nonneg hp (sub_nonneg.mpr hp'))]
    linarith only [sq_nonneg (p - 1 / 2)]
  linarith only [(pair hp hp' hu hu' hv hv').2,
    mul_nonneg (sub_nonneg.mpr hσ) (sq_nonneg (D p u v))]

/-! ## Averaging the pointwise inequality -/

theorem H_nonneg {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : 0 ≤ H u := by
  have h : 1 - u ≤ Real.sqrt (1 - u) := by
    apply sq_order (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (sub_nonneg.mpr hu')]
    linarith only [mul_nonneg hu (sub_nonneg.mpr hu')]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr h)

private theorem sum_bound {ι : Type*} (s : Finset ι) (f g h : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hfg : ∀ i, h i ^ 2 ≤ f i * g i) :
    (∑ i ∈ s, h i) ^ 2 ≤ (∑ i ∈ s, f i) * (∑ i ∈ s, g i) := by
  have ha : |∑ i ∈ s, h i| ≤ ∑ i ∈ s, Real.sqrt (f i) * Real.sqrt (g i) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    apply sq_order (by positivity)
    rw [sq_abs, mul_pow, Real.sq_sqrt (hf i), Real.sq_sqrt (hg i)]
    exact hfg i
  have ha' := mul_self_le_mul_self (abs_nonneg _) ha
  rw [← sq, ← sq, sq_abs] at ha'
  apply ha'.trans
  have hc := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (f i)) (fun i => Real.sqrt (g i))
  simp only [fun i => Real.sq_sqrt (hf i), fun i => Real.sq_sqrt (hg i)] at hc
  exact hc

/-- The counterpart of `pair` under an arbitrary finite nonnegative measure.
Setting each weight equal to the reciprocal of the cardinality gives the
Cauchy–Schwarz step in the removal induction. -/
theorem pair_sum {ι : Type*} (s : Finset ι) (w u v : ι → ℝ) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    0 ≤ (∑ i ∈ s, w i * D p (u i) (v i)) ∧
    sigma p ^ 2 * (∑ i ∈ s, w i * (W (v i) - W (u i))) ^ 2 ≤
      (∑ i ∈ s, w i * D p (u i) (v i)) *
        (2 * (∑ i ∈ s, w i * S (u i) (v i)) +
          (1 + sigma p) * (∑ i ∈ s, w i * D p (u i) (v i))) := by
  have hpairs (i : ι) := pair hp hp' (hu i).1 (hu i).2 (hv i).1 (hv i).2
  have hd (i : ι) := mul_nonneg (hw i) (hpairs i).1
  refine ⟨Finset.sum_nonneg (fun i _ => hd i), ?_⟩
  rw [← mul_pow, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_bound s _ _ _ hd
  · intro i
    have hs : 0 ≤ S (u i) (v i) :=
      div_nonneg (add_nonneg (H_nonneg (hu i).1 (hu i).2) (H_nonneg (hv i).1 (hv i).2))
        (by norm_num)
    have hσ : 0 ≤ sigma p := Real.sqrt_nonneg _
    exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hw i) hs))
      (mul_nonneg (by positivity) (hd i))
  · intro i
    calc
      _ = w i ^ 2 * (sigma p ^ 2 * (W (v i) - W (u i)) ^ 2) := by ring
      _ ≤ w i ^ 2 * (D p (u i) (v i) *
          (2 * S (u i) (v i) + (1 + sigma p) * D p (u i) (v i))) :=
        mul_le_mul_of_nonneg_left (hpairs i).2 (sq_nonneg _)
      _ = _ := by ring

/-- Substitution of the three expectation identities in Section 6.2. -/
theorem removal_normalize {σ x b y z : ℝ} (hσ : 0 < σ)
    (h0 : 0 ≤ 2 * σ * (b - (y + z) / 2))
    (h : σ ^ 2 * (2 * x - 2 * σ * (y - z)) ^ 2 ≤
      (2 * σ * (b - (y + z) / 2)) *
        (2 * (2 * σ * ((y + z) / 2)) + (1 + σ) * (2 * σ * (b - (y + z) / 2)))) :
    (y + z) / 2 ≤ b ∧
      ((y + z) / 2) ^ 2 + (x - σ * (y - z)) ^ 2 ≤
        b ^ 2 + σ * (b - (y + z) / 2) ^ 2 := by
  constructor
  · apply sub_nonneg.mp
    apply le_of_mul_le_mul_left _ (show 0 < 2 * σ by positivity)
    rwa [mul_zero]
  · apply le_of_mul_le_mul_left _ (show 0 < 4 * σ ^ 2 by positivity)
    linarith only [h]

/-! ## Two scalar induction steps

Here `u, v` are the prescribed lower bounds on the normalized child costs
`y, z`. The two lemmas only assume the displayed profile inequalities at the
split under consideration. They do not certify that any numerical profile
satisfies these hypotheses at every split.
-/

set_option maxHeartbeats 800000 in
/-- Lemma 3, after the pointwise comparison and averaging. This proof
compares the quadratic expressions directly and avoids differentiating
the positive root at a possible zero. -/
theorem upper_tail_step {σ x b y z u v B : ℝ}
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 34 / 100)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : u ≤ y) (hz : v ≤ z)
    (hb : (y + z) / 2 ≤ b)
    (hmix : (x - σ * (y - z)) ^ 2 ≤ 2 * b * (b - (y + z) / 2))
    (hprofile : 2 * B * (B - (u + v) / 2) ≤ (x - σ * (u - v)) ^ 2) :
    B ≤ b := by
  let M := (y + z) / 2
  let A := (u + v) / 2
  let t := x - σ * (y - z)
  let e := (y - u) - (z - v)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAM : A ≤ M := by dsimp [A, M]; linarith only [hy, hz]
  have hMb : M ≤ b := hb
  have hb0 := hA.trans (hAM.trans hMb)
  have h8 : 8 * σ ^ 2 ≤ 1 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hσ') (show 0 ≤ 34 / 100 + σ by positivity)]
  have ht : (2 * σ * t) ^ 2 ≤ (b - M / 2) ^ 2 := by
    have ht' : t ^ 2 ≤ 2 * b * (b - M) := hmix
    calc
      (2 * σ * t) ^ 2 = (8 * σ ^ 2) * t ^ 2 / 2 := by ring
      _ ≤ 1 * t ^ 2 / 2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h8 (sq_nonneg _)) (by norm_num)
      _ = t ^ 2 / 2 := by ring
      _ ≤ 2 * b * (b - M) / 2 := div_le_div_of_nonneg_right ht' (by norm_num)
      _ = b * (b - M) := by ring
      _ ≤ _ := by linarith only [sq_nonneg M]
  have hmid : 0 ≤ b - M / 2 := by linarith only [hMb, hb0]
  have hp := sq_order hmid ht
  have hn := sq_order hmid (show (-(2 * σ * t)) ^ 2 ≤ (b - M / 2) ^ 2 by
    rw [neg_sq]; exact ht)
  have hcross : 2 * σ * t * e ≤ (2 * b - M) * (M - A) := by
    dsimp only [e, M, A] at hp hn ⊢
    linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hy),
      mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hz)]
  have he : e ^ 2 ≤ 4 * (M - A) ^ 2 := by
    dsimp [e, M, A]
    linarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz)]
  have hs : σ ^ 2 * e ^ 2 ≤ M * (M - A) := by
    linarith only [mul_le_mul_of_nonneg_right h8 (sq_nonneg e), he,
      mul_nonneg hA (sub_nonneg.mpr hAM), sq_nonneg (M - A)]
  have hbound : (x - σ * (u - v)) ^ 2 ≤ 2 * b * (b - A) := by
    have ht' : t ^ 2 ≤ 2 * b * (b - M) := hmix
    rw [show x - σ * (u - v) = t + σ * e by dsimp [t, e]; ring]
    linarith only [ht', hcross, hs]
  have hf : 2 * B * (B - A) ≤ 2 * b * (b - A) := hprofile.trans hbound
  apply le_of_not_gt
  intro hlt
  have hpos : 0 < B + b - A := by linarith only [hb0, hlt, hAM, hMb]
  linarith only [hf, mul_pos (sub_pos.mpr hlt) hpos]

/-- The lower bound on the section average from `B(t) ≥ t(1-t)`. -/
theorem profile_sum_lower {x m u v : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 4) (hl : x ≤ m) (hr : x ≤ 1 - m)
    (hu : (m + x) * (1 - (m + x)) ≤ u)
    (hv : (m - x) * (1 - (m - x)) ≤ v) :
    x ≤ u + v := by
  linarith only [hu, hv, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr),
    mul_nonneg hx (sub_nonneg.mpr hx')]

set_option maxHeartbeats 800000 in
/-- Lemma 4. The comparison of the two section pairs uses
`(y-z)² + (y+z)² = 2(y²+z²)`, so no derivative argument is required. -/
theorem refined_step {σ x b y z u v B : ℝ}
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 202 / 1000) (hx : 0 ≤ x)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hA : x ≤ u + v) (hy : u ≤ y) (hz : v ≤ z)
    (hb : (y + z) / 2 ≤ b)
    (hmix : ((y + z) / 2) ^ 2 + (x - σ * (y - z)) ^ 2 ≤
        b ^ 2 + σ * (b - (y + z) / 2) ^ 2)
    (hprofile : B ^ 2 + σ * (B - (u + v) / 2) ^ 2 ≤
        ((u + v) / 2) ^ 2 + (x - σ * (u - v)) ^ 2) :
    B ≤ b := by
  have h4 : 4 * σ ^ 2 + 4 * σ ≤ 1 := by
    linarith only [hσ', mul_nonneg (sub_nonneg.mpr hσ')
      (show 0 ≤ 202 / 1000 + σ by positivity)]
  have hsum : 0 ≤ y + z - (u + v) := by linarith only [hy, hz]
  have haux : 4 * σ * x ≤ (1 - 4 * σ ^ 2) * (y + z + u + v) / 2 := by
    have hcmp : x ≤ (y + z + u + v) / 2 := by linarith only [hA, hy, hz]
    linarith only [mul_le_mul_of_nonneg_left hcmp (show 0 ≤ 4 * σ by positivity),
      mul_nonneg (show 0 ≤ 1 - (4 * σ ^ 2 + 4 * σ) by linarith only [h4])
        (hx.trans hcmp)]
  have hgrad : ((u + v) / 2) ^ 2 + (x - σ * (u - v)) ^ 2 ≤
      ((y + z) / 2) ^ 2 + (x - σ * (y - z)) ^ 2 := by
    have hyy := mul_self_le_mul_self hu hy
    have hzz := mul_self_le_mul_self hv hz
    linarith only [mul_nonneg (sq_nonneg σ) (sub_nonneg.mpr hyy),
      mul_nonneg (sq_nonneg σ) (sub_nonneg.mpr hzz),
      mul_le_mul_of_nonneg_right haux hsum,
      mul_nonneg (mul_nonneg hσ hx) (sub_nonneg.mpr hz)]
  have hall := (hprofile.trans hgrad).trans hmix
  by_contra h
  have hlt : b < B := lt_of_not_ge h
  have hb0 : 0 ≤ b := by linarith only [hu, hv, hy, hz, hb]
  have hgap : (b - (y + z) / 2) ^ 2 ≤ (B - (u + v) / 2) ^ 2 := by
    rw [sq, sq]
    exact mul_self_le_mul_self (sub_nonneg.mpr hb) (by linarith only [hlt, hy, hz])
  linarith only [hall, mul_le_mul_of_nonneg_left hgap hσ,
    mul_pos (sub_pos.mpr hlt) (show 0 < B + b by linarith only [hb0, hlt])]

/-! ## A neighborhood of a dictator -/

/-- A square-root chord estimate obtained by a single squaring. -/
private theorem one_chord {q u v : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    Real.sqrt q * Real.sqrt (1 - v) + (1 - Real.sqrt q) * u ≤
      Real.sqrt (q * (1 - v) + (1 - q) * u) := by
  have h : 0 ≤ q * (1 - v) + (1 - q) * u :=
    add_nonneg (mul_nonneg hq (sub_nonneg.mpr hv')) (mul_nonneg (sub_nonneg.mpr hq') hu)
  have hr : Real.sqrt q ≤ 1 := sq_order (by norm_num)
    (by rw [Real.sq_sqrt hq, one_pow]; exact hq')
  have hs : Real.sqrt (1 - v) ≤ 1 := sq_order (by norm_num)
    (by rw [Real.sq_sqrt (sub_nonneg.mpr hv'), one_pow]; linarith only [hv])
  apply sq_order (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt h]
  apply sub_nonneg.mp
  calc
    0 ≤ u * ((1 - Real.sqrt q) ^ 2 * (1 - u) +
        2 * Real.sqrt q * (1 - Real.sqrt q) * (1 - Real.sqrt (1 - v))) :=
      mul_nonneg hu (add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu'))
        (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hr)) (sub_nonneg.mpr hs)))
    _ = Real.sqrt q ^ 2 * Real.sqrt (1 - v) ^ 2 + (1 - Real.sqrt q ^ 2) * u -
        (Real.sqrt q * Real.sqrt (1 - v) + (1 - Real.sqrt q) * u) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hq, Real.sq_sqrt (sub_nonneg.mpr hv')]

/-- The pointwise inequality whose average gives equation (40). -/
theorem error_pair {p u v : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (Real.sqrt p + Real.sqrt (1 - p)) * Real.sqrt (1 - v) +
      (2 - (Real.sqrt p + Real.sqrt (1 - p))) * u ≤
    Real.sqrt ((1 - p) * (1 - v) + p * u) +
      Real.sqrt (p * (1 - v) + (1 - p) * u) := by
  have hl := one_chord (sub_nonneg.mpr hp') (show 1 - p ≤ 1 by linarith only [hp])
    hu hu' hv hv'
  rw [show 1 - (1 - p) = p by ring] at hl
  linarith only [hl, one_chord hp hp' hu hu' hv hv']

/-- The ratio R from the first three refined rows of cert16.py. -/
def smallR (a b c d e t : ℝ) : ℝ :=
  (1 - t) * (a / (1 - 19 / 20 * t) + b / (1 - t / 2) +
    c + d / (1 + 2 * t) + e / (1 + 40 * t)) / 100000

set_option maxHeartbeats 500000 in
/-- Exact rational checks for the three endpoint margins in Proposition 1. -/
theorem smallR_endpoints :
    2047 / 1000 < smallR 4773 47264 30263 101672 92747 (1/25) ∧
    2044 / 1000 < smallR 4788 47241 30443 101306 92404 (1/25) ∧
    2041 / 1000 < smallR 4810 47243 30589 100946 92061 (1/25) := by
  norm_num [smallR]

/-- The final strict comparison in Proposition 1. -/
theorem strict_gain {σ δ C Z L : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hC : 1 ≤ C) (hC2 : C ^ 2 = 1 + 2 * σ)
    (hZ : 2 * σ * δ < Z) (hgain : C * Z - 2 * (C - 1) * δ ≤ 2 * L - C) :
    C / 2 < L := by
  have hZ0 : 0 ≤ Z := le_trans (by positivity) hZ.le
  have hs : C - 1 ≤ σ := by linarith only [hC2, sq_nonneg (C - 1)]
  linarith only [hgain, hZ, mul_le_mul_of_nonneg_right hs hδ.le,
    mul_le_mul_of_nonneg_right hC hZ0]

end NoiseStability.Pair
end
end


/- Module Compression -/
section
/-!
# Coordinate compression for the square root (Section 2)

Every compression sorts all two-point fibers of one coordinate simultaneously.
If neither orientation is already sorted, the high posterior strictly increases
on *every* positive fiber, past both original posteriors.  The proof pairs the
two input points and uses positivity of every other factor of the noise kernel.
The final induction sorts each coordinate once.  It preserves distinctions
between the two orientations of a dictator in the equality statement.
-/

noncomputable section
namespace NoiseStability
namespace Compression

variable {n : ℕ} {ρ : ℝ} {f : Cube n → ℝ}

/-- Reflect the cube in the hyperplane perpendicular to bit i. -/
def reflect (i : Fin n) (x : Cube n) : Cube n :=
  Function.update x i (!(x i))

@[simp] theorem reflect_at (i : Fin n) (x : Cube n) : reflect i x i = !(x i) := by
  simp [reflect]

theorem reflect_other {i j : Fin n} (h : j ≠ i) (x : Cube n) :
    reflect i x j = x j := Function.update_of_ne h _ _

@[simp] theorem reflect_twice (i : Fin n) (x : Cube n) :
    reflect i (reflect i x) = x := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp only [reflect_other h]

def reflection (i : Fin n) : Cube n ≃ Cube n where
  toFun := reflect i
  invFun := reflect i
  left_inv := reflect_twice i
  right_inv := reflect_twice i

theorem sum_reflect (i : Fin n) (v : Cube n → ℝ) :
    (∑ x, v (reflect i x)) = ∑ x, v x :=
  (reflection i).sum_comp v

theorem avg_reflect (i : Fin n) (v : Cube n → ℝ) :
    avg (fun x => v (reflect i x)) = avg v := by
  unfold avg
  rw [sum_reflect]

theorem avg_pair (i : Fin n) (v : Cube n → ℝ) :
    avg (fun x => v x + v (reflect i x)) = 2 * avg v := by
  rw [avg_add, avg_reflect, two_mul]

/-- The sorted indicator takes its larger value where the bit is true. -/
def sortBit (i : Fin n) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  if x i then max (f x) (f (reflect i x)) else min (f x) (f (reflect i x))

theorem sort_boolean (i : Fin n) (hf : Boolean f) : Boolean (sortBit i f) := by
  intro x
  have he : sortBit i f x = f x ∨ sortBit i f x = f (reflect i x) := by
    unfold sortBit
    split
    · exact max_choice _ _
    · exact min_choice _ _
  rcases he with h|h <;> rw [h] <;> exact hf _

theorem sort_reflected (i : Fin n) (f : Cube n → ℝ) :
    sortBit i (fun x => f (reflect i x)) = sortBit i f := by
  funext x
  simp only [sortBit, reflect_twice, max_comm (f (reflect i x)) (f x),
    min_comm (f (reflect i x)) (f x)]

theorem sort_pair (i : Fin n) (f : Cube n → ℝ) (x : Cube n) :
    sortBit i f x + sortBit i f (reflect i x) = f x + f (reflect i x) := by
  cases hi : x i <;> rcases le_total (f x) (f (reflect i x)) with h|h
  · simp [sortBit, hi, min_eq_left h, max_eq_left h]
  · simp [sortBit, hi, min_eq_right h, max_eq_right h, add_comm]
  · simp [sortBit, hi, min_eq_right h, max_eq_right h, add_comm]
  · simp [sortBit, hi, min_eq_left h, max_eq_left h]

theorem avg_sort (i : Fin n) (f : Cube n → ℝ) : avg (sortBit i f) = avg f := by
  have he := congrArg avg (funext (sort_pair i f))
  rw [avg_pair, avg_pair] at he
  linarith only [he]

theorem weight_reflected (ρ : ℝ) (i : Fin n) (x y : Cube n) :
    weight ρ (reflect i x) (reflect i y) = weight ρ x y := by
  unfold weight
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j
    cases hx : x i <;> cases hy : y i <;> simp [bitWeight, hx, hy]
  · rw [reflect_other hj, reflect_other hj]

theorem weight_strict (hρ : 0 < ρ) (hρ' : ρ < 1) (i : Fin n) (x y : Cube n)
    (hs : x i = y i) : weight ρ x (reflect i y) < weight ρ x y := by
  let P := ∏ j ∈ Finset.univ.erase i, bitWeight ρ (x j) (y j)
  have hp : 0 < P := by
    apply Finset.prod_pos
    intro j _
    unfold bitWeight
    split <;> linarith
  have he : (∏ j ∈ Finset.univ.erase i, bitWeight ρ (x j) (reflect i y j)) = P := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [reflect_other (Finset.mem_erase.mp hj).1]
  unfold weight
  rw [← Finset.mul_prod_erase Finset.univ (fun j => bitWeight ρ (x j) (reflect i y j))
    (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ
    (fun j => bitWeight ρ (x j) (y j)) (Finset.mem_univ i), he]
  apply mul_lt_mul_of_pos_right _ hp
  have hne : x i ≠ reflect i y i := by
    rw [hs, reflect_at]
    cases y i <;> decide
  rw [bitWeight, bitWeight, if_neg hne, if_pos hs]
  linarith

theorem noise_reflected (ρ : ℝ) (i : Fin n) (f : Cube n → ℝ) (x : Cube n) :
    noise ρ (fun y => f (reflect i y)) x = noise ρ f (reflect i x) := by
  calc
    _ = ∑ y, weight ρ (reflect i x) (reflect i y) * f (reflect i y) := by
      simp only [noise, weight_reflected]
    _ = _ := (reflection i).sum_comp (fun y => weight ρ (reflect i x) y * f y)

theorem half_reflected (ρ : ℝ) (i : Fin n) (f : Cube n → ℝ) :
    half ρ (fun y => f (reflect i y)) = half ρ f := by
  unfold half score
  simp only [noise_reflected]
  exact avg_reflect i (fun x => Real.sqrt (noise ρ f x))

theorem noise_pair (ρ : ℝ) (i : Fin n) (f : Cube n → ℝ) (x : Cube n) :
    noise ρ (sortBit i f) x + noise ρ (sortBit i f) (reflect i x) =
      noise ρ f x + noise ρ f (reflect i x) := by
  rw [← noise_reflected ρ i (sortBit i f) x, ← noise_reflected ρ i f x]
  simp only [noise, ← Finset.sum_add_distrib, ← mul_add, sort_pair]

/-- Pairing inputs makes the change on the preferred output a sum of
products whose factors always have the same sign. -/
theorem noise_gain (ρ : ℝ) (i : Fin n) (f : Cube n → ℝ) (x : Cube n) :
    2 * (noise ρ (sortBit i f) x - noise ρ f x) =
      ∑ y, (weight ρ x y - weight ρ x (reflect i y)) * (sortBit i f y - f y) := by
  let J := fun y => weight ρ x y * (sortBit i f y - f y)
  calc
    _ = ∑ y, (J y + J (reflect i y)) := by
      rw [Finset.sum_add_distrib, sum_reflect]
      simp only [J, noise, mul_sub, Finset.sum_sub_distrib]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      have h : sortBit i f (reflect i y) - f (reflect i y) = -(sortBit i f y - f y) := by
        linarith only [sort_pair i f y]
      dsimp only [J]
      rw [h]
      ring

theorem noise_gain_strict (hρ : 0 < ρ) (hρ' : ρ < 1)
    (i : Fin n) (hs : sortBit i f ≠ f) (x : Cube n) (hx : x i = true) :
    noise ρ f x < noise ρ (sortBit i f) x := by
  have hp (y : Cube n) (hy : sortBit i f y ≠ f y) :
      0 < (weight ρ x y - weight ρ x (reflect i y)) * (sortBit i f y - f y) := by
    cases hc : y i
    · have hw : weight ρ x y < weight ρ x (reflect i y) := by
        simpa only [reflect_twice] using
          weight_strict hρ hρ' i x (reflect i y) (by simp [hx,hc])
      have hs' : sortBit i f y ≤ f y := by
        simp only [sortBit, hc, Bool.false_eq_true, ↓reduceIte]
        exact min_le_left _ _
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hw) (sub_neg.mpr (lt_of_le_of_ne hs' hy))
    · have hw := weight_strict hρ hρ' i x y (hx.trans hc.symm)
      have hs' : f y ≤ sortBit i f y := by
        simp only [sortBit, hc, ↓reduceIte]
        exact le_max_left _ _
      exact mul_pos (sub_pos.mpr hw) (sub_pos.mpr (lt_of_le_of_ne hs' (Ne.symm hy)))
  have hd : ∃ y, sortBit i f y ≠ f y := by
    by_contra! hh
    exact hs (funext hh)
  obtain ⟨y, hy⟩ := hd
  have hsum : 0 < 2 * (noise ρ (sortBit i f) x - noise ρ f x) := by
    rw [noise_gain]
    refine Finset.sum_pos' ?_ ⟨y, Finset.mem_univ _, hp y hy⟩
    intro z _
    by_cases hz : sortBit i f z = f z
    · simp [hz]
    · exact (hp z hz).le
  linarith only [hsum]

theorem sqrt_strict {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : c+d = a+b) (h₁ : a < c) (h₂ : b < c) :
    Real.sqrt c + Real.sqrt d < Real.sqrt a + Real.sqrt b := by
  have hp : c*d < a*b := by
    have he : c*(c+d) = c*(a+b) := by rw [hs]
    nlinarith only [he, mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]
  have h := Real.sqrt_lt_sqrt (mul_nonneg hc hd) hp
  rw [Real.sqrt_mul hc, Real.sqrt_mul ha] at h
  apply lt_of_pow_lt_pow_left₀ 2 (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))
  nlinarith only [h, hs, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, Real.sq_sqrt hd]

theorem sort_strict (hρ : 0 < ρ) (hρ' : ρ < 1) (hf : Boolean f) (i : Fin n)
    (hs : sortBit i f ≠ f) (hr : sortBit i f ≠ fun x => f (reflect i x)) :
    half ρ (sortBit i f) < half ρ f := by
  let a := fun x => Real.sqrt (noise ρ (sortBit i f) x)
  let b := fun x => Real.sqrt (noise ρ f x)
  have ha := noise_mem (show -1 ≤ ρ by linarith) hρ'.le (sort_boolean i hf).mem
  have hb := noise_mem (show -1 ≤ ρ by linarith) hρ'.le hf.mem
  have hp (x : Cube n) (hx : x i = true) :
      a x + a (reflect i x) < b x + b (reflect i x) := by
    have h₁ := noise_gain_strict hρ hρ' i hs x hx
    have h₂ : noise ρ f (reflect i x) < noise ρ (sortBit i f) x := by
      have hne : sortBit i (fun y => f (reflect i y)) ≠ fun y => f (reflect i y) := by
        rw [sort_reflected]
        exact hr
      simpa only [sort_reflected, noise_reflected] using noise_gain_strict hρ hρ' i hne x hx
    exact sqrt_strict (hb x).1 (hb _).1 (ha x).1 (ha _).1 (noise_pair ρ i f x) h₁ h₂
  have hp' (x : Cube n) : a x + a (reflect i x) < b x + b (reflect i x) := by
    cases hx : x i
    · have hh := hp (reflect i x) (by simp [hx])
      rw [reflect_twice] at hh
      linarith only [hh]
    · exact hp x hx
  have havg : avg (fun x => a x + a (reflect i x)) <
      avg (fun x => b x + b (reflect i x)) :=
    div_lt_div_of_pos_right
      (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => hp' x)) (card_pos n)
  rw [avg_pair, avg_pair] at havg
  change avg a < avg b
  linarith only [havg]

theorem dictator_reflected (i : Fin n)
    (hd : Dictator (fun x => f (reflect i x))) : Dictator f := by
  obtain ⟨j,b,hj⟩ := hd
  by_cases he : j = i
  · subst j
    refine ⟨i, !b, ?_⟩
    intro x
    have h : f x = if (!(x i)) = b then 1 else 0 := by
      simpa only [reflect_twice, reflect_at] using hj (reflect i x)
    rw [h]
    cases x i <;> cases b <;> rfl
  · refine ⟨j,b,?_⟩
    intro x
    simpa only [reflect_twice, reflect_other he] using hj (reflect i x)

/-- In one coordinate equality requires a common orientation of all nonconstant fibers. -/
theorem compress_bit (hρ : 0 < ρ) (hρ' : ρ < 1) (hf : Boolean f) (i : Fin n) :
    half ρ (sortBit i f) ≤ half ρ f ∧
    (half ρ (sortBit i f) = half ρ f → Dictator (sortBit i f) → Dictator f) := by
  by_cases hs : sortBit i f = f
  · rw [hs]
    exact ⟨le_rfl, fun _ hd => hd⟩
  by_cases hr : sortBit i f = fun x => f (reflect i x)
  · rw [hr, half_reflected]
    exact ⟨le_rfl, fun _ hd => dictator_reflected i hd⟩
  have h := sort_strict hρ hρ' hf i hs hr
  exact ⟨h.le, fun he => False.elim (h.ne he)⟩

/-- Monotonicity on the coordinates already processed. -/
def Up (s : Finset (Fin n)) (f : Cube n → ℝ) : Prop :=
  ∀ x y : Cube n, x ≤ y → (∀ j, j ∉ s → x j = y j) → f x ≤ f y

private theorem sort_update (i : Fin n) (f : Cube n → ℝ) (x : Cube n) :
    sortBit i f x =
      if x i then max (f (Function.update x i false)) (f (Function.update x i true))
      else min (f (Function.update x i false)) (f (Function.update x i true)) := by
  have hs := Function.update_eq_self i x
  cases hi : x i
  · rw [hi] at hs
    simp [sortBit, reflect, hi, hs]
  · rw [hi] at hs
    simp [sortBit, reflect, hi, hs, max_comm]

theorem up_sort {s : Finset (Fin n)} (hf : Up s f) (i : Fin n) :
    Up (insert i s) (sortBit i f) := by
  intro x y hxy hrest
  have hu (b : Bool) : f (Function.update x i b) ≤ f (Function.update y i b) := by
    apply hf
    · intro j
      by_cases hj : j = i
      · subst j; simp
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact hxy j
    · intro j hj
      by_cases hji : j = i
      · subst j; simp
      · rw [Function.update_of_ne hji, Function.update_of_ne hji]
        exact hrest j (by simp [hji, hj])
  rw [sort_update, sort_update]
  cases hx : x i <;> cases hy : y i
  · exact min_le_min (hu false) (hu true)
  · exact le_trans (min_le_left _ _) (le_trans (hu false) (le_max_left _ _))
  · have h := hxy i
    rw [hx, hy] at h
    exact False.elim ((by decide : ¬ true ≤ false) h)
  · exact max_le_max (hu false) (hu true)

theorem compress_set (hρ : 0 < ρ) (hρ' : ρ < 1) (hf : Boolean f) (hb : Balanced f)
    (s : Finset (Fin n)) :
    ∃ g : Cube n → ℝ, Boolean g ∧ Balanced g ∧ Up s g ∧ half ρ g ≤ half ρ f ∧
      (half ρ g = half ρ f → Dictator g → Dictator f) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨f, hf, hb, ?_, le_rfl, fun _ hd => hd⟩
    intro x y _ he
    have hxy : x = y := funext fun j => he j (by simp)
    rw [hxy]
  | insert i s _ ih =>
    obtain ⟨g,hg,hgb,hu,hgf,heq⟩ := ih
    obtain ⟨hle,he⟩ := compress_bit hρ hρ' hg i
    refine ⟨sortBit i g, sort_boolean i hg, ?_, up_sort hu i, le_trans hle hgf, ?_⟩
    · unfold Balanced
      rw [avg_sort]
      exact hgb
    · intro h hd
      have h₁ : half ρ (sortBit i g) = half ρ g := by linarith only [h, hle, hgf]
      have h₂ : half ρ g = half ρ f := by linarith only [h, hle, hgf]
      exact heq h₂ (he h₁ hd)

end Compression

/-- The monotone reduction of Lemma 1, including its equality implication. -/
theorem compress {n : ℕ} {ρ : ℝ} {f : Cube n → ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hf : Boolean f) (hb : Balanced f) :
    ∃ g : Cube n → ℝ, Boolean g ∧ Balanced g ∧ Monotone g ∧ half ρ g ≤ half ρ f ∧
      (half ρ g = half ρ f → Dictator g → Dictator f) := by
  obtain ⟨g,hg,hgb,hu,hle,he⟩ :=
    Compression.compress_set hρ hρ' hf hb Finset.univ
  refine ⟨g,hg,hgb,?_,hle,he⟩
  intro x y hxy
  exact hu x y hxy (by simp)

end NoiseStability
end
end


/- Module CubicRows -/
section
/-!
# The polynomial certificate for the cubic comparison, mark 05

Parametrize h = (30+7w)/200 on the closed interval. The seven
univariate power polynomials are the coefficients in the basis
t^j (1-t)^(6-j). For each of them an identity in w certifies its
sign on [0,1]. The final identity is checked independently of the
coefficient generator. No substitution divides by 1-t or 1-w.
-/

noncomputable section
namespace NoiseStability.CubicCheck

set_option maxHeartbeats 10000000
set_option maxRecDepth 4096

def row0 (w : ℝ) :=
  (16641/1600000) + w * ((20769/4000000) + w * ((58163/80000000) + w * ((7889/400000000) + w * ((2401/16000000000) + w * ((0/1) + w * ((0/1) + w * ((0/1) + w * ((0/1) + w * ((0/1) + w * ((0/1) + w * ((0/1) + w * ((0/1) + w * ((0/1) + w * ((0/1) + w * ((0/1) + w * ((0/1)))))))))))))))))

lemma row0_nn {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) : 0 ≤ row0 w := by
  have hv := sub_nonneg.mpr hu
  have he : row0 w =
      (16641/1600000) * w^0 * (1-w)^16 +
      (686409/4000000) * w^1 * (1-w)^15 +
      (106134863/80000000) * w^2 * (1-w)^14 +
      (2551893799/400000000) * w^3 * (1-w)^13 +
      (341728451281/16000000000) * w^4 * (1-w)^12 +
      (211134132223/4000000000) * w^5 * (1-w)^11 +
      (796911574613/8000000000) * w^6 * (1-w)^10 +
      (117152019941/800000000) * w^7 * (1-w)^9 +
      (542326154403/3200000000) * w^8 * (1-w)^8 +
      (309848868219/2000000000) * w^9 * (1-w)^7 +
      (445970769321/4000000000) * w^10 * (1-w)^6 +
      (15625821883/250000000) * w^11 * (1-w)^5 +
      (85627197299/3200000000) * w^12 * (1-w)^4 +
      (6765711239/800000000) * w^13 * (1-w)^3 +
      (14887759373/8000000000) * w^14 * (1-w)^2 +
      (1018921873/4000000000) * w^15 * (1-w)^1 +
      (261436561/16000000000) * w^16 * (1-w)^0 := by
    unfold row0
    ring
  rw [he]
  positivity

def row1 (w : ℝ) :=
  (91234055073/320000000000) + w * ((-2079441343/400000000000) + w * ((-111795834409/8000000000000) + w * ((52640632919/40000000000000) + w * ((60203804871/320000000000000) + w * ((31929552039/4000000000000000) + w * ((12823623351/80000000000000000) + w * ((625069137/400000000000000000) + w * ((190238433/32000000000000000000) + w * ((0/1) + w * ((0/1) + w * ((0/1) + w * ((0/1) + w * ((0/1) + w * ((0/1) + w * ((0/1) + w * ((0/1)))))))))))))))))

lemma row1_nn {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) : 0 ≤ row1 w := by
  have hv := sub_nonneg.mpr hu
  have he : row1 w =
      (91234055073/320000000000) * w^0 * (1-w)^16 +
      (1822601660117/400000000000) * w^1 * (1-w)^15 +
      (272966536981691/8000000000000) * w^2 * (1-w)^14 +
      (6356776653232789/40000000000000) * w^3 * (1-w)^13 +
      (164887661576387687/320000000000000) * w^4 * (1-w)^12 +
      (4933067850228462889/4000000000000000) * w^5 * (1-w)^11 +
      (180313700325241221431/80000000000000000) * w^6 * (1-w)^10 +
      (1283441733423896926187/400000000000000000) * w^7 * (1-w)^9 +
      (115062062174932360715073/32000000000000000000) * w^8 * (1-w)^8 +
      (12730455937367357403753/4000000000000000000) * w^9 * (1-w)^7 +
      (17740669602814016126191/8000000000000000000) * w^10 * (1-w)^6 +
      (4814411934156614222251/4000000000000000000) * w^11 * (1-w)^5 +
      (1596306841554330453527/3200000000000000000) * w^12 * (1-w)^4 +
      (610506513947006935111/4000000000000000000) * w^13 * (1-w)^3 +
      (260086018027465367171/8000000000000000000) * w^14 * (1-w)^2 +
      (17230145059142915263/4000000000000000000) * w^15 * (1-w)^1 +
      (8558260365107721793/32000000000000000000) * w^16 * (1-w)^0 := by
    unfold row1
    ring
  rw [he]
  positivity

def row2 (w : ℝ) :=
  (806928696226103643/1024000000000000000) + w * ((-83835193313202639/2560000000000000000) + w * ((-2315658736798032661/51200000000000000000) + w * ((95322271590610617/51200000000000000000) + w * ((653498030651423377/2048000000000000000000) + w * ((786814670580782193/12800000000000000000000) + w * ((1538428438708879053/256000000000000000000000) + w * ((387783633526380833/1280000000000000000000000) + w * ((181474139727194097/20480000000000000000000000) + w * ((8072507894535497/51200000000000000000000000) + w * ((8647112831595819/5120000000000000000000000000) + w * ((256908131737761/25600000000000000000000000000) + w * ((26063143799483/1024000000000000000000000000000) + w * ((0/1) + w * ((0/1) + w * ((0/1) + w * ((0/1)))))))))))))))))

lemma row2_nn {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) : 0 ≤ row2 w := by
  have hv := sub_nonneg.mpr hu
  have he : row2 w =
      (806928696226103643/1024000000000000000) * w^0 * (1-w)^16 +
      (32193312655730943081/2560000000000000000) * w^1 * (1-w)^15 +
      (4814105960625863033639/51200000000000000000) * w^2 * (1-w)^14 +
      (22385625688329594615463/51200000000000000000) * w^3 * (1-w)^13 +
      (2898325667174324429982177/2048000000000000000000) * w^4 * (1-w)^12 +
      (5409664407249627033630121/1600000000000000000000) * w^5 * (1-w)^11 +
      (1578847546159814001232126763/256000000000000000000000) * w^6 * (1-w)^10 +
      (11215182211364041454885057483/1280000000000000000000000) * w^7 * (1-w)^9 +
      (200658561416297909957424126849/20480000000000000000000000) * w^8 * (1-w)^8 +
      (443003872435981325291803448957/51200000000000000000000000) * w^9 * (1-w)^7 +
      (30792861271745180962544384010719/5120000000000000000000000000) * w^10 * (1-w)^6 +
      (83349644664587458273308255880831/25600000000000000000000000000) * w^11 * (1-w)^5 +
      (1378023676834753679486713652608683/1024000000000000000000000000000) * w^12 * (1-w)^4 +
      (105098087062192722237866247669583/256000000000000000000000000000) * w^13 * (1-w)^3 +
      (44634942516508409102245360149149/512000000000000000000000000000) * w^14 * (1-w)^2 +
      (2947231278013129115106350928233/256000000000000000000000000000) * w^15 * (1-w)^1 +
      (729384056963204846609965663723/1024000000000000000000000000000) * w^16 * (1-w)^0 := by
    unfold row2
    ring
  rw [he]
  positivity

def row3 (w : ℝ) :=
  (3037196777394358189938321/3276800000000000000000000) + w * ((-18937270918449039204111/2048000000000000000000000) + w * ((-520885599927205713759517/8192000000000000000000000) + w * ((-116825534322545868964697/40960000000000000000000000) + w * ((534060323159365419815531/1638400000000000000000000000) + w * ((2787781731495959430309217/20480000000000000000000000000) + w * ((5541652702941038929681961/409600000000000000000000000000) + w * ((400367777733979390232527/409600000000000000000000000000) + w * ((2053539277515417010444727/32768000000000000000000000000000) + w * ((127098620332385510379487/40960000000000000000000000000000) + w * ((443318623185210337982921/4096000000000000000000000000000000) + w * ((53474735453794654978097/20480000000000000000000000000000000) + w * ((7108277449717064785451/163840000000000000000000000000000000) + w * ((200041520279453264503/409600000000000000000000000000000000) + w * ((29191688879745915523/8192000000000000000000000000000000000) + w * ((3118687398566086529/204800000000000000000000000000000000000) + w * ((949165729998374161/32768000000000000000000000000000000000000)))))))))))))))))

lemma row3_nn {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) : 0 ≤ row3 w := by
  have hv := sub_nonneg.mpr hu
  have he : row3 w =
      (3037196777394358189938321/3276800000000000000000000) * w^0 * (1-w)^16 +
      (30353030503025132860179099/2048000000000000000000000) * w^1 * (1-w)^15 +
      (909501911363273308915490123/8192000000000000000000000) * w^2 * (1-w)^14 +
      (21184030355302537401407483013/40960000000000000000000000) * w^3 * (1-w)^13 +
      (2747415567678350794096710669691/1638400000000000000000000000) * w^4 * (1-w)^12 +
      (82178499079887018112541667135867/20480000000000000000000000000) * w^5 * (1-w)^11 +
      (3002465234802578689604907949101201/409600000000000000000000000000) * w^6 * (1-w)^10 +
      (4271291728056018446255890565145837/409600000000000000000000000000) * w^7 * (1-w)^9 +
      (382566325852270760192907774127911767/32768000000000000000000000000000) * w^8 * (1-w)^8 +
      (422755525180700760355169953760475957/40960000000000000000000000000000) * w^9 * (1-w)^7 +
      (29412123921278300006180574499161748321/4096000000000000000000000000000000) * w^10 * (1-w)^6 +
      (79671223690934779966005847267627224227/20480000000000000000000000000000000) * w^11 * (1-w)^5 +
      (263588988163818094638138624976301091931/163840000000000000000000000000000000) * w^12 * (1-w)^4 +
      (201105516926753384749000375169879930413/409600000000000000000000000000000000) * w^13 * (1-w)^3 +
      (854225173282824292260235495221051839003/8192000000000000000000000000000000000) * w^14 * (1-w)^2 +
      (2820024614966036015647408367098362022179/204800000000000000000000000000000000000) * w^15 * (1-w)^1 +
      (27907587789805292686469440264087407950801/32768000000000000000000000000000000000000) * w^16 * (1-w)^0 := by
    unfold row3
    ring
  rw [he]
  positivity

def row4 (w : ℝ) :=
  (4601695482123928441239/8192000000000000000000) + w * ((103679436199785736381/3276800000000000000000) + w * ((-8104643962338299253269/163840000000000000000000) + w * ((-10852136318244251952607/1638400000000000000000000) + w * ((2906555210995680024599/16384000000000000000000000) + w * ((94082888159714181506793/819200000000000000000000000) + w * ((5251079835062765168059/327680000000000000000000000) + w * ((25617584993868163679733/16384000000000000000000000000) + w * ((16121016749157020932609/163840000000000000000000000000) + w * ((6447131576507226581907/1638400000000000000000000000000) + w * ((8427003489515510572197/81920000000000000000000000000000) + w * ((11745643041016831163/6553600000000000000000000000000) + w * ((33981346422422230461/1638400000000000000000000000000000) + w * ((2519684849964286823/16384000000000000000000000000000000) + w * ((108774094646595469/163840000000000000000000000000000000) + w * ((10430392637344771/8192000000000000000000000000000000000) + w * ((0/1)))))))))))))))))

lemma row4_nn {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) : 0 ≤ row4 w := by
  have hv := sub_nonneg.mpr hu
  have he : row4 w =
      (4601695482123928441239/8192000000000000000000) * w^0 * (1-w)^16 +
      (147772652608964638801553/16384000000000000000000) * w^1 * (1-w)^15 +
      (11113724090284929262006081/163840000000000000000000) * w^2 * (1-w)^14 +
      (519687562107323130431360233/1638400000000000000000000) * w^3 * (1-w)^13 +
      (16910882141062172796098172789/16384000000000000000000000) * w^4 * (1-w)^12 +
      (2030229346883056352328306463193/819200000000000000000000000) * w^5 * (1-w)^11 +
      (7441540239916969103594766951141/1638400000000000000000000000) * w^6 * (1-w)^10 +
      (106181973610440444136973068111533/16384000000000000000000000000) * w^7 * (1-w)^9 +
      (1192117972587523947865257544755079/163840000000000000000000000000) * w^8 * (1-w)^8 +
      (10565789740409033069949135515809427/1638400000000000000000000000000) * w^9 * (1-w)^7 +
      (368394489040970041292939328572725647/81920000000000000000000000000000) * w^10 * (1-w)^6 +
      (399981825513755592117773154346534139/163840000000000000000000000000000) * w^11 * (1-w)^5 +
      (1657103424286344284852662695291688311/1638400000000000000000000000000000) * w^12 * (1-w)^4 +
      (5064707173835708582836624764671218263/16384000000000000000000000000000000) * w^13 * (1-w)^3 +
      (10769298008310325954278707001306836759/163840000000000000000000000000000000) * w^14 * (1-w)^2 +
      (71165690114393515678666187975268296171/8192000000000000000000000000000000000) * w^15 * (1-w)^1 +
      (4403940224334773959967097625921284721/8192000000000000000000000000000000000) * w^16 * (1-w)^0 := by
    unfold row4
    ring
  rw [he]
  positivity

def row5 (w : ℝ) :=
  (28553823066518545203/163840000000000000000) + w * ((21698762458912602609/819200000000000000000) + w * ((-323005814173820008007/16384000000000000000000) + w * ((-190183748155250542203/40960000000000000000000) + w * ((-141593784285899305157/1638400000000000000000000) + w * ((482336380156923735247/8192000000000000000000000) + w * ((1892496876974629954889/163840000000000000000000000) + w * ((201645588849373850083/204800000000000000000000000) + w * ((766637784600238210849/16384000000000000000000000000) + w * ((112368067996805892607/81920000000000000000000000000) + w * ((42479905565200038803/1638400000000000000000000000000) + w * ((1303043333522961317/4096000000000000000000000000000) + w * ((402269233033652593/163840000000000000000000000000000) + w * ((8891213818019169/819200000000000000000000000000000) + w * ((343859097934443/16384000000000000000000000000000000) + w * ((0/1) + w * ((0/1)))))))))))))))))

lemma row5_nn {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) : 0 ≤ row5 w := by
  have hv := sub_nonneg.mpr hu
  have he : row5 w =
      (28553823066518545203/163840000000000000000) * w^0 * (1-w)^16 +
      (2306004607780396218849/819200000000000000000) * w^1 * (1-w)^15 +
      (348832499721722503210693/16384000000000000000000) * w^2 * (1-w)^14 +
      (2049979172488824270647401/20480000000000000000000) * w^3 * (1-w)^13 +
      (536387063596441212814675583/1638400000000000000000000) * w^4 * (1-w)^12 +
      (6470581127350273150997835027/8192000000000000000000000) * w^5 * (1-w)^11 +
      (238239606929258098774596771029/163840000000000000000000000) * w^6 * (1-w)^10 +
      (853407824439772257200305566641/409600000000000000000000000) * w^7 * (1-w)^9 +
      (38472974905517759894124486231109/16384000000000000000000000000) * w^8 * (1-w)^8 +
      (171091632268388540738439850761767/81920000000000000000000000000) * w^9 * (1-w)^7 +
      (2393659752047229194954103272856983/1638400000000000000000000000000) * w^10 * (1-w)^6 +
      (407198355567814146541118408690839/512000000000000000000000000000) * w^11 * (1-w)^5 +
      (54111099235325537170315221517310493/163840000000000000000000000000000) * w^12 * (1-w)^4 +
      (82850673319032815870161280379385029/819200000000000000000000000000000) * w^13 * (1-w)^3 +
      (352854739953336614227220274905170383/16384000000000000000000000000000000) * w^14 * (1-w)^2 +
      (23340186438102674700250050747188113/8192000000000000000000000000000000) * w^15 * (1-w)^1 +
      (2890033148187896448591139967275123/16384000000000000000000000000000000) * w^16 * (1-w)^0 := by
    unfold row5
    ring
  rw [he]
  positivity

def row6 (w : ℝ) :=
  (9058837990867587/409600000000000000) + w * ((49891652917015203/8192000000000000000) + w * ((-3999232747642797/1280000000000000000) + w * ((-518827837594099537/409600000000000000000) + w * ((-54734975242295789/819200000000000000000) + w * ((1711333584731371237/81920000000000000000000) + w * ((152821744444354769/51200000000000000000000) + w * ((363622583306688769/2048000000000000000000000) + w * ((247167088815675329/40960000000000000000000000) + w * ((21032287014892153/163840000000000000000000000) + w * ((895297109923279/512000000000000000000000000) + w * ((609635540114559/40960000000000000000000000000) + w * ((29634195897341/409600000000000000000000000000) + w * ((1259557135291/8192000000000000000000000000000) + w * ((0/1) + w * ((0/1) + w * ((0/1)))))))))))))))))

lemma row6_nn {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) : 0 ≤ row6 w := by
  have hv := sub_nonneg.mpr hu
  have he : row6 w =
      (9058837990867587/409600000000000000) * w^0 * (1-w)^16 +
      (2948719809994643043/8192000000000000000) * w^1 * (1-w)^15 +
      (112319954411262614721/40960000000000000000) * w^2 * (1-w)^14 +
      (5316445062153144705653/409600000000000000000) * w^3 * (1-w)^13 +
      (34997780920506803035469/819200000000000000000) * w^4 * (1-w)^12 +
      (8493498120146920948885237/81920000000000000000000) * w^5 * (1-w)^11 +
      (78603276412818736243047187/409600000000000000000000) * w^6 * (1-w)^10 +
      (141474905568252259989668061/512000000000000000000000) * w^7 * (1-w)^9 +
      (12811697075701231392741740249/40960000000000000000000000) * w^8 * (1-w)^8 +
      (45753847198597683401641473401/163840000000000000000000000) * w^9 * (1-w)^7 +
      (802740780438488152463983526207/4096000000000000000000000000) * w^10 * (1-w)^6 +
      (4381303165699871298267880795729/40960000000000000000000000000) * w^11 * (1-w)^5 +
      (18229737190090739801593523460791/409600000000000000000000000000) * w^12 * (1-w)^4 +
      (111786258953673935800637543870571/8192000000000000000000000000000) * w^13 * (1-w)^3 +
      (23815751491198640573825634214793/8192000000000000000000000000000) * w^14 * (1-w)^2 +
      (3149548736903037509186656486153/8192000000000000000000000000000) * w^15 * (1-w)^1 +
      (194746506472544942901759907911/8192000000000000000000000000000) * w^16 * (1-w)^0 := by
    unfold row6
    ring
  rw [he]
  positivity

def cert (w t : ℝ) : ℝ :=
  row0 w * t^0 * (1-t)^6 +
  row1 w * t^1 * (1-t)^5 +
  row2 w * t^2 * (1-t)^4 +
  row3 w * t^3 * (1-t)^3 +
  row4 w * t^4 * (1-t)^2 +
  row5 w * t^5 * (1-t)^1 +
  row6 w * t^6 * (1-t)^0

theorem cert_nn {w t : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ cert w t := by
  have ht1 := sub_nonneg.mpr ht'
  have h0 := row0_nn hw hu
  have h1 := row1_nn hw hu
  have h2 := row2_nn hw hu
  have h3 := row3_nn hw hu
  have h4 := row4_nn hw hu
  have h5 := row5_nn hw hu
  have h6 := row6_nn hw hu
  unfold cert
  positivity

end NoiseStability.CubicCheck
end
end


/- Module Dictators -/
section
/-!
# Dictators, endpoint equalities and the sign of the correlation
The proofs are finite sums over the actual noise kernel.
-/
noncomputable section
namespace NoiseStability
variable {n : ℕ}

def SharpHalf (ρ : ℝ) (f : Cube n → ℝ) : Prop :=
  benchmark ρ ≤ half ρ f ∧ (half ρ f = benchmark ρ ↔ Dictator f)

def coordinate (i : Fin n) (b : Bool) (x : Cube n) : ℝ := if x i = b then 1 else 0

theorem coordinate_boolean (i : Fin n) (b : Bool) : Boolean (coordinate i b) := by
  intro x
  unfold coordinate
  split <;> simp

theorem coordinate_dictator (i : Fin n) (b : Bool) : Dictator (coordinate i b) :=
  ⟨i, b, fun _ => rfl⟩

theorem noise_coordinate (ρ : ℝ) (i : Fin n) (b : Bool) (x : Cube n) :
    noise ρ (coordinate i b) x = bitWeight ρ (x i) b := by
  let g : Fin n → Bool → ℝ :=
    fun j c => bitWeight ρ (x j) c * (if j = i then (if c = b then 1 else 0) else 1)
  have h (y : Cube n) : ∏ j, g j (y j) = weight ρ x y * coordinate i b y := by
    dsimp [g]
    rw [Finset.prod_mul_distrib]
    have h' : (∏ j, if j = i then (if y j = b then (1:ℝ) else 0) else 1) =
        coordinate i b y := Fintype.prod_ite_eq' i (fun j => if y j = b then 1 else 0)
    rw [h']
    rfl
  have hh := Fintype.prod_sum (ι := Fin n) (κ := fun _ => Bool) g
  simp_rw [h] at hh
  change (∑ y : Cube n, weight ρ x y * coordinate i b y) = _
  rw [← hh, Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · cases b <;> simp [g, Fintype.sum_bool]
  · intro j _ hj
    simpa [g, hj] using bitWeight_sum ρ (x j)

theorem coordinate_balanced (i : Fin n) (b : Bool) : Balanced (coordinate i b) := by
  let x : Cube n := fun _ => false
  have h := noise_coordinate 0 i b x
  rw [noise_zero] at h
  simpa [Balanced, bitWeight] using h

theorem Dictator.boolean {f : Cube n → ℝ} (hf : Dictator f) : Boolean f := by
  obtain ⟨i, b, h⟩ := hf
  have : f = coordinate i b := funext h
  rw [this]
  exact coordinate_boolean i b

theorem Dictator.balanced {f : Cube n → ℝ} (hf : Dictator f) : Balanced f := by
  obtain ⟨i, b, h⟩ := hf
  have : f = coordinate i b := funext h
  rw [this]
  exact coordinate_balanced i b

lemma avg_two_values {f : Cube n → ℝ} (hf : Boolean f) (hb : Balanced f)
    (g : ℝ → ℝ) : avg (fun x => g (f x)) = (g 0 + g 1) / 2 := by
  have h : (fun x => g (f x)) = (fun x => g 0 + (g 1 - g 0) * f x) := by
    funext x
    rcases hf x with h | h <;> rw [h] <;> ring
  unfold Balanced at hb
  rw [h, avg_add, avg_const, avg_mul, hb]
  ring

theorem score_dictator (φ : ℝ → ℝ) (ρ : ℝ) {f : Cube n → ℝ} (hd : Dictator f) :
    score φ ρ f = target φ ρ := by
  obtain ⟨i, b, h⟩ := hd
  have he : f = coordinate i b := funext h
  rw [he]
  let g : ℝ → ℝ := fun t => φ ((1-ρ)/2 + ρ*t)
  have H : (fun x => φ (noise ρ (coordinate i b) x)) =
      (fun x => g (coordinate i b x)) := by
    funext x
    rw [noise_coordinate]
    dsimp [g]
    congr 1
    unfold bitWeight coordinate
    split <;> ring
  unfold score
  rw [H, avg_two_values (coordinate_boolean i b) (coordinate_balanced i b)]
  have A : g 0 = φ ((1 - ρ) / 2) := by simp [g]
  have B : g 1 = φ ((1 + ρ) / 2) := by dsimp [g]; congr 1; ring
  rw [A, B]
  rfl

theorem score_zero (φ : ℝ → ℝ) {f : Cube n → ℝ} (hb : Balanced f) :
    score φ 0 f = target φ 0 := by
  unfold Balanced at hb
  simp only [score, noise_zero, hb, avg_const, target, sub_zero, add_zero]
  ring

theorem score_one (φ : ℝ → ℝ) {f : Cube n → ℝ} (hf : Boolean f) (hb : Balanced f) :
    score φ 1 f = target φ 1 := by
  simp only [score, noise_one, avg_two_values hf hb, target]
  norm_num

def antipode (n : ℕ) : Cube n ≃ Cube n where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem noise_neg (ρ : ℝ) (f : Cube n → ℝ) (x : Cube n) :
    noise (-ρ) f x = noise ρ f (antipode n x) := by
  have h (a b : Bool) : bitWeight (-ρ) a b = bitWeight ρ (!a) b := by
    cases a <;> cases b <;> simp [bitWeight, sub_eq_add_neg]
  simp only [noise, weight, h]
  rfl

theorem score_neg (φ : ℝ → ℝ) (ρ : ℝ) (f : Cube n → ℝ) :
    score φ (-ρ) f = score φ ρ f := by
  unfold score avg
  simp_rw [noise_neg]
  rw [(antipode n).sum_comp (fun x => φ (noise ρ f x))]

theorem target_neg (φ : ℝ → ℝ) (ρ : ℝ) : target φ (-ρ) = target φ ρ := by
  simp only [target, sub_neg_eq_add, ← sub_eq_add_neg, add_comm (φ ((1+ρ)/2))]

theorem benchmark_formula {ρ : ℝ} (h : -1 ≤ ρ) (h' : ρ ≤ 1) :
    benchmark ρ = Real.sqrt (1 + Real.sqrt (1-ρ^2)) / 2 := by
  let p := (1-ρ)/2
  let q := (1+ρ)/2
  have hp : 0 ≤ p := by unfold p; linarith
  have hq : 0 ≤ q := by unfold q; linarith
  have hr : 1-ρ^2 = (2 * (Real.sqrt p * Real.sqrt q))^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hq]
    unfold p q
    ring
  have he : (Real.sqrt p + Real.sqrt q)^2 = 1 + Real.sqrt (1-ρ^2) := by
    rw [hr, Real.sqrt_sq (by positivity), add_sq, Real.sq_sqrt hp, Real.sq_sqrt hq]
    have : p + q = 1 := by unfold p q; ring
    linarith
  change (Real.sqrt p + Real.sqrt q)/2 = _
  rw [← he, Real.sqrt_sq (by positivity)]

end NoiseStability
end
end


/- Module Expansion -/
section
/-!
# First variation at zero flip probability

This proves (9) for each fixed finite cube. The derivative of the noise
average at flip probability zero is the unnormalized cube Laplacian.
At a zero of the indicator this gives the neighbor count. On the support
the power is differentiable and the contribution vanishes at scale p^α.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace NoiseStability
variable {n : ℕ}

private lemma bit_derivative (a b : Bool) :
    HasDerivAt (fun p : ℝ => bitWeight (1 - 2*p) a b)
      (if a = b then -1 else 1) 0 := by
  by_cases h : a = b
  · have he : (fun p : ℝ => bitWeight (1 - 2*p) a b) = fun p => 1 - p := by
      funext p
      rw [bitWeight, if_pos h]
      ring
    rw [he, if_pos h]
    exact (hasDerivAt_id' (0 : ℝ)).const_sub 1
  · have he : (fun p : ℝ => bitWeight (1 - 2*p) a b) = fun p => p := by
      funext p
      rw [bitWeight, if_neg h]
      ring
    rw [he, if_neg h]
    exact hasDerivAt_id' _

/-- In the i-th summand of the product rule all other coordinates must agree. -/
private lemma factor_erased (x y : Cube n) (i : Fin n) (w : ℝ) :
    ((∏ j ∈ (Finset.univ.erase i), bitWeight 1 (x j) (y j)) *
      (if x i = y i then (-1 : ℝ) else 1)) * w =
      (if y = Function.update x i (!x i) then w else 0) - (if y = x then w else 0) := by
  by_cases h : ∀ j : Fin n, j ≠ i → x j = y j
  · have hprod : (∏ j ∈ (Finset.univ.erase i), bitWeight 1 (x j) (y j)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      norm_num [bitWeight, h j (Finset.mem_erase.mp hj).1]
    have hflip : Function.update x i (!x i) ≠ x := by
      intro he
      have hi := congrFun he i
      rw [Function.update_self] at hi
      cases hxi : x i <;> simp [hxi] at hi
    rw [hprod, one_mul]
    by_cases hi : x i = y i
    · have hy : y = x := by
        funext j
        by_cases hj : j = i
        · subst j
          exact hi.symm
        · exact (h j hj).symm
      rw [if_pos hi, if_neg (show y ≠ Function.update x i (!x i) by
        rw [hy]; exact Ne.symm hflip), if_pos hy]
      ring
    · have hy : y = Function.update x i (!x i) := by
        funext j
        by_cases hj : j = i
        · subst j
          rw [Function.update_self]
          cases hxi : x i <;> cases hyi : y i <;> simp_all
        · rw [Function.update_of_ne hj]
          exact (h j hj).symm
      rw [if_neg hi, if_pos hy, if_neg (show y ≠ x by rw [hy]; exact hflip)]
      ring
  · push_neg at h
    obtain ⟨j, hj, hxy⟩ := h
    have hprod : (∏ k ∈ (Finset.univ.erase i), bitWeight 1 (x k) (y k)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      simp [bitWeight, hxy]
    have hyx : y ≠ x := fun he => hxy (congrFun he.symm j)
    have hy : y ≠ Function.update x i (!x i) := by
      intro he
      have he' := congrFun he j
      rw [Function.update_of_ne hj] at he'
      exact hxy he'.symm
    simp [hprod, hyx, hy]

private theorem kernel_term_derivative (f : Cube n → ℝ) (x y : Cube n) :
    HasDerivAt (fun p : ℝ => weight (1 - 2*p) x y * f y)
      (∑ i : Fin n,
        ((if y = Function.update x i (!x i) then f y else 0) - (if y = x then f y else 0))) 0 := by
  have h := HasDerivAt.finset_prod (u := Finset.univ)
    (f := fun i : Fin n => fun p : ℝ => bitWeight (1 - 2*p) (x i) (y i))
    (f' := fun i => if x i = y i then (-1 : ℝ) else 1)
    (fun i _ => bit_derivative (x i) (y i))
  refine (h.mul_const (f y)).congr_deriv ?_
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_zero, sub_zero, smul_eq_mul]
  exact factor_erased x y i (f y)

/-- First derivative of a noisy function, in the flip probability parameter. -/
theorem noise_derivative (f : Cube n → ℝ) (x : Cube n) :
    HasDerivAt (fun p : ℝ => noise (1 - 2*p) f x) (degree f x - n * f x) 0 := by
  have h := HasDerivAt.sum (u := Finset.univ)
    (A := fun y : Cube n => fun p : ℝ => weight (1 - 2*p) x y * f y)
    (A' := fun y => ∑ i : Fin n,
      ((if y = Function.update x i (!x i) then f y else 0) - (if y = x then f y else 0)))
    (fun y _ => kernel_term_derivative f x y)
  refine h.congr_deriv ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_sub_distrib, Fintype.sum_ite_eq']
  simp [degree, Finset.sum_sub_distrib, nsmul_eq_mul]

private theorem boundary_at_zero {f : Cube n → ℝ} (hf : Boolean f) {α : ℝ} (ha : 0 < α)
    {x : Cube n} (hx : f x = 0) :
    Tendsto (fun p : ℝ => ((noise (1 - 2*p) f x) ^ α - f x) / p^α)
      (𝓝[>] 0) (𝓝 ((degree f x)^α)) := by
  have h : Tendsto (fun p : ℝ => noise (1 - 2*p) f x / p)
      (𝓝[>] 0) (𝓝 (degree f x)) := by
    simpa only [zero_add, zero_mul, mul_zero, sub_zero, noise_one, hx, smul_eq_mul, div_eq_mul_inv,
      mul_comm] using (noise_derivative f x).tendsto_slope_zero_right
  refine (h.rpow_const (Or.inr ha.le)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with p (hp : 0 < p) (hp' : p < 1)
  have hnonneg := (noise_mem (show -1 ≤ 1 - 2*p by linarith)
      (by linarith) hf.mem x).1
  rw [hx, sub_zero, Real.div_rpow hnonneg hp.le]

private theorem boundary_at_one {f : Cube n → ℝ} {α : ℝ} (ha' : α < 1)
    {x : Cube n} (hx : f x = 1) :
    Tendsto (fun p : ℝ => ((noise (1 - 2*p) f x) ^ α - f x) / p^α)
      (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
  have h0 : noise (1 - 2*(0:ℝ)) f x ≠ 0 := by simp [noise_one, hx]
  have h := ((noise_derivative f x).rpow_const (p := α) (Or.inl h0)).tendsto_slope_zero_right
  have hpow : Tendsto (fun p : ℝ => p ^ (1-α)) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    have h' := ((Real.continuous_rpow_const (sub_nonneg.mpr ha'.le)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [Real.zero_rpow (sub_pos.mpr ha').ne'] using h'
  have hmul := h.mul hpow
  simp only [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
  simp only [zero_add, mul_zero, sub_zero, noise_one, hx, Real.one_rpow, smul_eq_mul,
    Real.rpow_sub hp, Real.rpow_one]
  field_simp

/-- Equation (9) of the paper. This is a one-sided limit through positive
flip probabilities, with the cube dimension fixed. -/
theorem first_variation {f : Cube n → ℝ} (hf : Boolean f) {α : ℝ}
    (ha : 0 < α) (ha' : α < 1) :
    Tendsto (fun p : ℝ => (score (fun t => t ^ α) (1-2*p) f - avg f) / p^α)
      (𝓝[>] 0) (𝓝 (boundary α f)) := by
  have h (x : Cube n) :
      Tendsto (fun p : ℝ => ((noise (1 - 2*p) f x)^α - f x) / p^α)
        (𝓝[>] 0) (𝓝 (if f x = 0 then (degree f x)^α else 0)) := by
    rcases hf x with hx | hx
    · rw [if_pos hx]
      exact boundary_at_zero hf ha hx
    · rw [if_neg (by rw [hx]; norm_num : f x ≠ 0)]
      exact boundary_at_one ha' hx
  have ht := tendsto_finset_sum (Finset.univ : Finset (Cube n)) (fun x _ => h x)
  refine (ht.div_const (Fintype.card (Cube n) : ℝ)).congr' ?_
  filter_upwards with p
  unfold score avg
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
  ring

end NoiseStability
end
end


/- Module Interpolation -/
section
/-!
# Two-point Hermite interpolation (Section 12.2)

We solve the four contact equations explicitly and prove a sign criterion
using the mean value theorem. For the residual R, the function
U(t) = t^(3/2) R''(t) has no three ordered arguments where its values
are respectively nonnegative, nonpositive and nonnegative. This also
handles the endpoint t = 0, where the first derivative can be singular.
-/

noncomputable section
open Set
namespace NoiseStability
namespace Hermite

/-- Four prescribed values and slopes, with no regularity assumptions. -/
theorem solve {p q : ℝ} (hp : 0 < p) (hpq : p < q) (F G : ℝ → ℝ) :
    ∃ A B C D : ℝ,
      F p = A - B * Real.sqrt p + C * p + D * p^2 ∧
      F q = A - B * Real.sqrt q + C * q + D * q^2 ∧
      G p + B / 2 * p ^ (-(1/2 : ℝ)) - C - 2*D*p = 0 ∧
      G q + B / 2 * q ^ (-(1/2 : ℝ)) - C - 2*D*q = 0 := by
  let u := Real.sqrt p
  let v := Real.sqrt q
  have hu : 0 < u := Real.sqrt_pos.2 hp
  have hq := hp.trans hpq
  have hv : 0 < v := Real.sqrt_pos.2 hq
  have hu2 : u ^ 2 = p := Real.sq_sqrt hp.le
  have hv2 : v ^ 2 = q := Real.sq_sqrt hq.le
  have huv : u < v := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hu.le hv.le)]
  let L := (q-p) * (u⁻¹ + v⁻¹) / 4 - (v-u)
  have hLpos : 0 < L := by
    have hL : L = (v-u)^3 / (4*u*v) := by
      dsimp only [L]
      rw [← hu2, ← hv2]
      field_simp
      ring
    rw [hL]
    exact div_pos (pow_pos (sub_pos.mpr huv) 3) (by positivity)
  let B := (F q - F p - (q-p) * (G p + G q) / 2) / L
  let D := (G q - G p + B / 2 * (v⁻¹ - u⁻¹)) / (2 * (q-p))
  let C := G p + B / 2 * u⁻¹ - 2 * D * p
  let A := F p + B * u - C * p - D * p ^ 2
  have hB : B * L = F q - F p - (q-p) * (G p + G q) / 2 :=
    div_mul_cancel₀ _ hLpos.ne'
  have hD : D * (2 * (q-p)) = G q - G p + B / 2 * (v⁻¹ - u⁻¹) :=
    div_mul_cancel₀ _ (by have : 0 < q-p := sub_pos.mpr hpq; positivity)
  have hCp : G p + B / 2 * u⁻¹ - C - 2*D*p = 0 := by
    dsimp only [C]
    ring
  have hCq : G q + B / 2 * v⁻¹ - C - 2*D*q = 0 := by linarith only [hD, hCp]
  refine ⟨A, B, C, D, ?_, ?_, ?_, ?_⟩
  · change F p = A - B * u + C * p + D * p^2
    dsimp only [A]
    ring
  · change F q = A - B * v + C * q + D * q^2
    dsimp only [A]
    dsimp only [L] at hB
    have hsum : G p + G q = 2*C + 2*D*(p+q) - B/2*(u⁻¹ + v⁻¹) := by
      linarith only [hCp, hCq]
    calc
      F q = (F q - F p - (q-p) * (G p + G q) / 2) + F p + (q-p) * (G p + G q) / 2 := by ring
      _ = _ := by rw [← hB, hsum]; ring
  · rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow]
    exact hCp
  · rw [Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow]
    exact hCq

private def PosDiff (f g : ℝ → ℝ) : Prop := ∀ t, 0 < t → HasDerivAt f (g t) t

private theorem secant {f g : ℝ → ℝ} (hd : PosDiff f g) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hc : ContinuousOn f (Icc a b)) :
    ∃ c ∈ Ioo a b, g c = (f b - f a) / (b - a) :=
  exists_hasDerivAt_eq_slope f g hab hc (fun t ht => hd t (ha.trans_lt ht.1))

private theorem posSecant {f g : ℝ → ℝ} (hd : PosDiff f g) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∃ c ∈ Ioo a b, g c = (f b - f a) / (b - a) :=
  secant hd ha.le hab fun t ht => (hd t (ha.trans_le ht.1)).continuousAt.continuousWithinAt

/-- A mean value argument for two double zeros. -/
private theorem signCriterion {f g h : ℝ → ℝ} {p q : ℝ}
    (hc : Continuous f) (hd : PosDiff f g) (hd' : PosDiff g h)
    (hp : 0 < p) (hpq : p < q) (fp : f p = 0) (fq : f q = 0)
    (gp : g p = 0) (gq : g q = 0)
    (shape : ∀ x y z, 0 < x → x < y → y < z → 0 ≤ h x → h y ≤ 0 → 0 ≤ h z → False) :
    ∀ t, 0 ≤ t → t ≠ p → t ≠ q → f t < 0 := by
  have impossible : ∀ a b c d, 0 < a → a < b → b < c → c < d →
      g a ≤ g b → g c ≤ g b → g c ≤ g d → False := by
    intro a b c d ha hab hbc hcd gab gbc gcd
    obtain ⟨x, hx, ex⟩ := posSecant hd' ha hab
    obtain ⟨y, hy, ey⟩ := posSecant hd' (ha.trans hab) hbc
    obtain ⟨z, hz, ez⟩ := posSecant hd' ((ha.trans hab).trans hbc) hcd
    refine shape x y z (ha.trans hx.1) (hx.2.trans hy.1) (hy.2.trans hz.1) ?_ ?_ ?_
    · rw [ex]
      exact div_nonneg (sub_nonneg.mpr gab) (sub_nonneg.mpr hab.le)
    · rw [ey]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr gbc) (sub_nonneg.mpr hbc.le)
    · rw [ez]
      exact div_nonneg (sub_nonneg.mpr gcd) (sub_nonneg.mpr hcd.le)
  obtain ⟨r, hr, er⟩ := posSecant hd hp hpq
  rw [fp, fq, sub_self, zero_div] at er
  intro t ht tp tq
  by_contra! hf
  rcases lt_or_gt_of_ne tp with htp | hpt
  · obtain ⟨a, ha, ea⟩ := secant hd ht htp hc.continuousOn
    have ga : g a ≤ 0 := by
      rw [ea, fp]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hf) (sub_nonneg.mpr htp.le)
    exact impossible a p r q (ht.trans_lt ha.1) ha.2 hr.1 hr.2
      (by rwa [gp]) (by rw [er, gp]) (by rw [er, gq])
  rcases lt_or_gt_of_ne tq with htq | hqt
  · obtain ⟨a, ha, ea⟩ := posSecant hd hp hpt
    obtain ⟨b, hb, eb⟩ := posSecant hd (hp.trans hpt) htq
    have ga : 0 ≤ g a := by
      rw [ea, fp]
      exact div_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hpt.le)
    have gb : g b ≤ 0 := by
      rw [eb, fq]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hf) (sub_nonneg.mpr htq.le)
    exact impossible p a b q hp ha.1 (ha.2.trans hb.1) hb.2
      (by rwa [gp]) (gb.trans ga) (by rwa [gq])
  · obtain ⟨a, ha, ea⟩ := posSecant hd (hp.trans hpq) hqt
    have ga : 0 ≤ g a := by
      rw [ea, fq]
      exact div_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hqt.le)
    exact impossible p r q a hp hr.1 hr.2 ha.1
      (by rw [gp, er]) (by rw [gq, er]) (by rwa [gq])

private theorem twoRoots {f g h : ℝ → ℝ} {p q : ℝ}
    (hd : PosDiff f g) (hd' : PosDiff g h)
    (hp : 0 < p) (hpq : p < q) (fp : f p = 0) (fq : f q = 0)
    (gp : g p = 0) (gq : g q = 0) :
    ∃ x y, 0 < x ∧ x < y ∧ h x = 0 ∧ h y = 0 := by
  obtain ⟨r, hr, er⟩ := posSecant hd hp hpq
  rw [fp, fq, sub_self, zero_div] at er
  obtain ⟨x, hx, ex⟩ := posSecant hd' hp hr.1
  obtain ⟨y, hy, ey⟩ := posSecant hd' (hp.trans hr.1) hr.2
  exact ⟨x, y, hp.trans hx.1, hx.2.trans hy.1,
    by rw [ex, er, gp, sub_self, zero_div], by rw [ey, gq, er, sub_self, zero_div]⟩

private def first (α x : ℝ) : ℝ :=
  if α = 1 then Real.log x + 1 else (α * x ^ (α - 1) - 1) / (α - 1)

private theorem tsallisContinuous {α : ℝ} (hα : 0 < α) : Continuous (tsallis α) := by
  by_cases h : α = 1
  · simp only [show tsallis α = (fun t => t * Real.log t) from
      funext (fun t => if_pos h)]
    exact Real.continuous_mul_log
  · have hfun : tsallis α = (fun t => (t ^ α - t) / (α - 1)) :=
      funext (fun t => if_neg h)
    rw [hfun]
    exact ((Real.continuous_rpow_const hα.le).sub continuous_id).div_const _

private theorem tsallisFirst (α : ℝ) : PosDiff (tsallis α) (first α) := by
  intro t ht
  by_cases h : α = 1
  · have hfun : tsallis α = (fun t => t * Real.log t) := funext (fun t => if_pos h)
    rw [hfun, first, if_pos h]
    exact Real.hasDerivAt_mul_log ht.ne'
  · have hfun : tsallis α = (fun t => (t ^ α - t) / (α - 1)) :=
      funext (fun t => if_neg h)
    rw [hfun, first, if_neg h]
    exact ((Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).sub
      (hasDerivAt_id' t)).div_const _

private theorem tsallisSecond (α : ℝ) :
    PosDiff (first α) (fun t => α * t ^ (α - 2)) := by
  intro t ht
  by_cases h : α = 1
  · subst α
    have hfun : first 1 = (fun t => Real.log t + 1) := funext (fun _ => if_pos rfl)
    dsimp only
    rw [hfun, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg ht.le,
      Real.rpow_one, one_mul]
    exact (Real.hasDerivAt_log ht.ne').add_const _
  · have hfun : first α = (fun t => (α * t ^ (α - 1) - 1) / (α - 1)) :=
      funext (fun t => if_neg h)
    rw [hfun]
    have d := (((Real.hasDerivAt_rpow_const (p := α-1) (Or.inl ht.ne')).const_mul
      α).sub_const 1).div_const (α-1)
    rw [show α - 1 - 1 = α - 2 by ring] at d
    have he : α * ((α - 1) * t ^ (α - 2)) / (α - 1) = α * t ^ (α - 2) := by
      apply (div_eq_iff (sub_ne_zero.mpr h)).2
      ring
    rw [he] at d
    exact d

private def residual (α A B C D t : ℝ) :=
  tsallis α t - (A - B * Real.sqrt t + C*t + D*t^2)

private def slopeR (α B C D t : ℝ) :=
  first α t + B / 2 * t ^ (-(1/2 : ℝ)) - C - 2*D*t

private def curvature (α B D t : ℝ) :=
  α * t ^ (α - 2) - B / 4 * t ^ (-(3/2 : ℝ)) - 2*D

private theorem residualContinuous {α : ℝ} (hα : 0 < α) (A B C D : ℝ) :
    Continuous (residual α A B C D) := by
  unfold residual
  exact (tsallisContinuous hα).sub
    (((continuous_const.sub (continuous_const.mul Real.continuous_sqrt)).add
    (continuous_const.mul continuous_id)).add (continuous_const.mul (continuous_id.pow 2)))

private theorem residualFirst (α A B C D : ℝ) :
    PosDiff (residual α A B C D) (slopeR α B C D) := by
  intro t ht
  have hs : HasDerivAt Real.sqrt ((1/2 : ℝ) * t ^ (-(1/2 : ℝ))) t := by
    rw [show Real.sqrt = (fun x : ℝ => x ^ (1/2 : ℝ)) from funext Real.sqrt_eq_rpow]
    have h := Real.hasDerivAt_rpow_const (p := 1/2) (Or.inl ht.ne')
    rw [show (1/2 : ℝ) - 1 = -(1/2 : ℝ) by norm_num] at h
    exact h
  have d := (tsallisFirst α t ht).sub
    ((((hs.const_mul B).const_sub A).add ((hasDerivAt_id' t).const_mul C)).add
      ((hasDerivAt_pow 2 t).const_mul D))
  have h : slopeR α B C D t =
      first α t - ((-(B * ((1/2 : ℝ) * t ^ (-(1/2 : ℝ)))) + C * 1)
        + D * ((↑(2 : ℕ) : ℝ) * t ^ (2 - 1 : ℕ))) := by
    unfold slopeR
    norm_num
    ring
  rw [h]
  exact d

private theorem residualSecond (α B C D : ℝ) :
    PosDiff (slopeR α B C D) (curvature α B D) := by
  intro t ht
  have h := Real.hasDerivAt_rpow_const (p := -(1/2 : ℝ)) (Or.inl ht.ne')
  rw [show -(1/2 : ℝ) - 1 = -(3/2 : ℝ) by norm_num] at h
  have d := (((tsallisSecond α t ht).add (h.const_mul (B/2))).sub_const C).sub
    ((hasDerivAt_id' t).const_mul (2*D))
  have e : curvature α B D t =
      α * t ^ (α - 2) + B / 2 * (-(1/2 : ℝ) * t ^ (-(3/2 : ℝ))) - 2*D * 1 := by
    unfold curvature
    ring
  rw [e]
  exact d

/-- The scaled curvature extends continuously to zero. -/
private def scaled (α B D t : ℝ) :=
  α * t ^ (α - 1/2) - B / 4 - (2*D) * t ^ (3/2 : ℝ)

private theorem scaled_eq {t : ℝ} (ht : 0 < t) (α B D : ℝ) :
    scaled α B D t = t ^ (3/2 : ℝ) * curvature α B D t := by
  have h1 : t ^ (3/2 : ℝ) * t ^ (α - 2) = t ^ (α - 1/2) := by
    rw [← Real.rpow_add ht, show 3/2 + (α - 2) = α - 1/2 by ring]
  have h2 : t ^ (3/2 : ℝ) * t ^ (-(3/2 : ℝ)) = 1 := by
    rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  unfold scaled curvature
  linarith only [congrArg (fun u : ℝ => α*u) h1, congrArg (fun u : ℝ => B*u) h2]

private def falling (α D t : ℝ) := α * (α - 1/2) - 3*D * t ^ (2 - α)

private theorem scaledDiff (α B D : ℝ) :
    PosDiff (scaled α B D) (fun t => t ^ (α - 3/2) * falling α D t) := by
  intro t ht
  have h := Real.hasDerivAt_rpow_const (p := α-1/2) (Or.inl ht.ne')
  have k := Real.hasDerivAt_rpow_const (p := 3/2) (Or.inl ht.ne')
  rw [show α - 1/2 - 1 = α - 3/2 by ring] at h
  rw [show (3/2 : ℝ) - 1 = 1/2 by norm_num] at k
  have e : t ^ (α - 3/2) * falling α D t =
      α * ((α - 1/2) * t ^ (α - 3/2)) - (2*D) * (3/2 * t ^ (1/2 : ℝ)) := by
    have e' : t ^ (α - 3/2) * t ^ (2 - α) = t ^ (1/2 : ℝ) := by
      rw [← Real.rpow_add ht, show (α - 3/2) + (2 - α) = 1/2 by ring]
    unfold falling
    rw [← e']
    ring
  dsimp only
  rw [e]
  exact ((h.const_mul α).sub_const (B/4)).sub (k.const_mul (2*D))

private theorem noValley {α B D x y z : ℝ} (ha : 1/2 < α) (hb : α < 2) (hd : 0 < D)
    (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z)
    (ex : 0 ≤ scaled α B D x) (ey : scaled α B D y ≤ 0) (ez : 0 ≤ scaled α B D z) :
    False := by
  have hc : Continuous (scaled α B D) :=
    ((continuous_const.mul (Real.continuous_rpow_const (sub_nonneg.mpr ha.le))).sub
      continuous_const).sub (continuous_const.mul
      (Real.continuous_rpow_const (show (0 : ℝ) ≤ 3/2 by norm_num)))
  obtain ⟨u, hu, eu⟩ := secant (scaledDiff α B D) hx hxy hc.continuousOn
  obtain ⟨v, hv, ev⟩ := secant (scaledDiff α B D) (hx.trans hxy.le) hyz hc.continuousOn
  have hu0 := hx.trans_lt hu.1
  have huv := hu.2.trans hv.1
  have hv0 := hu0.trans huv
  have hu' : falling α D u ≤ 0 := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hu0 (α - 3/2))
    rw [mul_zero, eu]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ey.trans ex)) (sub_nonneg.mpr hxy.le)
  have hv' : 0 ≤ falling α D v := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hv0 (α - 3/2))
    rw [mul_zero, ev]
    exact div_nonneg (sub_nonneg.mpr (ey.trans ez)) (sub_nonneg.mpr hyz.le)
  have hf : falling α D v < falling α D u := by
    unfold falling
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow hu0.le huv (sub_pos.mpr hb)) (by positivity)) _
  exact (not_lt_of_ge (hu'.trans hv')) hf

private theorem coefficients {α B D x y : ℝ} (ha : 1/2 < α) (hb : α < 2)
    (hx : 0 < x) (hxy : x < y)
    (ex : curvature α B D x = 0) (ey : curvature α B D y = 0) :
    0 < B ∧ 0 < D := by
  have sx : scaled α B D x = 0 := by rw [scaled_eq hx, ex, mul_zero]
  have sy : scaled α B D y = 0 := by rw [scaled_eq (hx.trans hxy), ey, mul_zero]
  have hd : 0 < D := by
    by_contra! hD
    have h1 := mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow hx.le hxy (sub_pos.mpr ha)) (show 0 < α by linarith)
    have h2 := mul_le_mul_of_nonpos_left
      (Real.rpow_lt_rpow hx.le hxy (show (0 : ℝ) < 3/2 by norm_num)).le
      (show 2*D ≤ 0 by linarith)
    unfold scaled at sx sy
    linarith only [sx, sy, h1, h2]
  refine ⟨?_, hd⟩
  by_contra! hB
  have h0 : 0 ≤ scaled α B D 0 := by
    unfold scaled
    rw [Real.zero_rpow (sub_pos.mpr ha).ne',
      Real.zero_rpow (show (3/2 : ℝ) ≠ 0 by norm_num)]
    linarith only [hB]
  exact noValley ha hb hd le_rfl hx hxy h0 sx.le sy.ge

/-- The Hermite polynomial is a strict majorant away from its contacts. -/
theorem strict {α p q : ℝ} (ha : 1/2 < α) (hb : α < 2)
    (hp : 0 < p) (hpq : p < q) :
    ∃ A B C D : ℝ, 0 < B ∧ 0 < D ∧
      (∀ t : ℝ, 0 ≤ t → t ≠ p → t ≠ q →
        tsallis α t < A - B * Real.sqrt t + C*t + D*t^2) ∧
      tsallis α p = A - B * Real.sqrt p + C*p + D*p^2 ∧
      tsallis α q = A - B * Real.sqrt q + C*q + D*q^2 := by
  obtain ⟨A, B, C, D, fp, fq, gp, gq⟩ := solve hp hpq (tsallis α) (first α)
  have rp : residual α A B C D p = 0 := sub_eq_zero.mpr fp
  have rq : residual α A B C D q = 0 := sub_eq_zero.mpr fq
  have dr := residualFirst α A B C D
  have ddr := residualSecond α B C D
  obtain ⟨x, y, hx, hxy, ex, ey⟩ := twoRoots dr ddr hp hpq rp rq gp gq
  obtain ⟨hB, hD⟩ := coefficients ha hb hx hxy ex ey
  refine ⟨A, B, C, D, hB, hD, ?_, fp, fq⟩
  intro t ht tp tq
  apply sub_neg.mp
  refine signCriterion (residualContinuous (by linarith : 0 < α) A B C D) dr ddr
    hp hpq rp rq gp gq ?_ t ht tp tq
  intro a b c ha' hab hbc ea eb ec
  have hb' := ha'.trans hab
  have hc' := hb'.trans hbc
  refine noValley (B := B) ha hb hD ha'.le hab hbc ?_ ?_ ?_
  · rw [scaled_eq ha']
    exact mul_nonneg (Real.rpow_nonneg ha'.le _) ea
  · rw [scaled_eq hb']
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hb'.le _) eb
  · rw [scaled_eq hc']
    exact mul_nonneg (Real.rpow_nonneg hc'.le _) ec

end Hermite

/-- Lemma 12. The same proof works at the logarithmic order α = 1. -/
theorem two_contact {α p q : ℝ} (hα : 1/2 < α) (hα₂ : α < 2)
    (hp : 0 < p) (hpq : p < q) : Majorant α p q := by
  obtain ⟨A, B, C, D, hB, hD, h, ep, eq⟩ := Hermite.strict hα hα₂ hp hpq
  refine ⟨A, B, C, D, hB, hD, ?_, ep, eq⟩
  intro t ht _
  by_cases tp : t = p
  · subst t
    exact ep.le
  by_cases tq : t = q
  · subst t
    exact eq.le
  exact (h t ht tp tq).le

end NoiseStability
end
end


/- Module Majority -/
section
/-!
# Odd majority and the coefficient in the small-noise expansion

The exterior degree is zero off the last losing layer. On that layer it
equals the number of zero bits. The cardinality of the layer follows from
an explicit bijection with the fixed-cardinality powerset of the coordinates.
-/
noncomputable section

namespace NoiseStability

namespace Layers

variable {n : ℕ}

/-- The set of positive coordinates. -/
def ones (x : Cube n) : Finset (Fin n) := Finset.univ.filter (fun i => x i = true)

@[simp] theorem mem_ones {x : Cube n} {i : Fin n} : i ∈ ones x ↔ x i = true := by
  simp [ones]

def invert (x : Cube n) : Cube n := fun i => !(x i)

def invertEquiv (n : ℕ) : Cube n ≃ Cube n where
  toFun := invert
  invFun := invert
  left_inv x := by funext i; simp [invert]
  right_inv x := by funext i; simp [invert]

theorem card_invert (x : Cube n) :
    (ones x).card + (ones (invert x)).card = n := by
  have he : ones (invert x) = Finset.univ.filter (fun i => ¬ x i = true) := by
    ext i
    cases hi : x i <;> simp [invert, hi]
  rw [he, ones, Finset.filter_card_add_filter_neg_card_eq_card,
    Finset.card_univ, Fintype.card_fin]

/-- Layer count from the bijection taking a bit vector to its support. -/
theorem layer_card (n k : ℕ) :
    (Finset.univ.filter (fun x : Cube n => (ones x).card = k)).card = n.choose k := by
  calc
    _ = (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
      refine Finset.card_bij (fun x _ => ones x) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro x _ y _ h
        funext i
        change ones x = ones y at h
        have hi : i ∈ ones x ↔ i ∈ ones y := by rw [h]
        cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢
      · intro s hs
        let x : Cube n := fun i => decide (i ∈ s)
        have hx : ones x = s := by ext i; simp [x]
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hx⟩
        rw [hx]
        exact (Finset.mem_powersetCard.mp hs).2
    _ = _ := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem ones_update_true (x : Cube n) (i : Fin n) (h : x i = true) :
    ones (Function.update x i (!(x i))) = (ones x).erase i := by
  ext j
  by_cases hj : j = i
  · subst j; simp [h]
  · simp [Function.update_of_ne hj, hj]

theorem ones_update_false (x : Cube n) (i : Fin n) (h : x i = false) :
    ones (Function.update x i (!(x i))) = insert i (ones x) := by
  ext j
  by_cases hj : j = i
  · subst j; simp [h]
  · simp [Function.update_of_ne hj, hj]

end Layers

open Layers

/-- The odd majority used to show sharpness in Theorem 1. -/
def majority (k : ℕ) (x : Cube (2*k+1)) : ℝ :=
  if k < (ones x).card then 1 else 0

theorem majority_boolean (k : ℕ) : Boolean (majority k) := by
  intro x
  unfold majority
  split <;> simp

theorem majority_antipodal (k : ℕ) (x : Cube (2*k+1)) :
    majority k x + majority k (invert x) = 1 := by
  have hc := card_invert x
  have ht : k < (ones (invert x)).card ↔ ¬ k < (ones x).card := by omega
  unfold majority
  by_cases h : k < (ones x).card
  · have h' : ¬ k < (ones (invert x)).card := fun hh => ht.mp hh h
    simp [h, h']
  · simp [h, ht.mpr h]

theorem majority_balanced (k : ℕ) : Balanced (majority k) := by
  have hm : avg (fun x => majority k (invert x)) = avg (majority k) := by
    unfold avg
    exact congrArg (fun t : ℝ => t / Fintype.card (Cube (2*k+1)))
      ((invertEquiv (2*k+1)).sum_comp (majority k))
  have he : (fun x => majority k x + majority k (invert x)) = (fun _ => (1 : ℝ)) :=
    funext (majority_antipodal k)
  have hs := congrArg avg he
  rw [avg_add, hm, avg_const] at hs
  unfold Balanced
  linarith only [hs]

/-- On the losing side, only a zero bit on level k can lead to a win. -/
theorem majority_flipped (k : ℕ) (x : Cube (2*k+1)) (hx : (ones x).card ≤ k)
    (i : Fin (2*k+1)) :
    majority k (Function.update x i (!(x i))) =
      if (ones x).card = k then (if invert x i = true then 1 else 0) else 0 := by
  unfold majority
  cases hi : x i
  · have hm : i ∉ ones x := by simp [hi]
    have ht := ones_update_false x i hi
    rw [hi] at ht
    rw [ht, Finset.card_insert_of_not_mem hm]
    have hs : k < (ones x).card + 1 ↔ (ones x).card = k := by omega
    by_cases h : (ones x).card = k
    · simp [invert, hi, h]
    · rw [if_neg (mt hs.mp h), if_neg h]
  · have hm : ¬ k < ((ones x).erase i).card :=
      not_lt_of_ge (le_trans (Finset.card_le_card (Finset.erase_subset _ _)) hx)
    have ht := ones_update_true x i hi
    rw [hi] at ht
    rw [ht, if_neg hm]
    simp [invert, hi]

theorem degree_majority_outside (k : ℕ) (x : Cube (2*k+1)) (hx : (ones x).card ≤ k) :
    degree (majority k) x = if (ones x).card = k then (k + 1 : ℝ) else 0 := by
  unfold degree
  simp_rw [majority_flipped k x hx]
  by_cases h : (ones x).card = k
  · simp only [if_pos h]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc := card_invert x
    have he : (ones (invert x)).card = k+1 := by omega
    change ((ones (invert x)).card : ℝ) = _
    rw [he, Nat.cast_add, Nat.cast_one]
  · simp [h]

theorem majority_boundary_value (k : ℕ) {α : ℝ} (ha : 0 < α) (x : Cube (2*k+1)) :
    (if majority k x = 0 then degree (majority k) x ^ α else 0) =
    if (ones x).card = k then (k+1 : ℝ)^α else 0 := by
  by_cases hc : (ones x).card ≤ k
  · have hz : majority k x = 0 := if_neg (not_lt.mpr hc)
    rw [if_pos hz, degree_majority_outside k x hc]
    by_cases h : (ones x).card = k <;> simp [h, Real.zero_rpow ha.ne']
  · have ho : majority k x = 1 := if_pos (lt_of_not_ge hc)
    have hne : (ones x).card ≠ k := by omega
    simp [ho, hne]

/-- Exact leading coefficient for odd majority, Section 12.1. -/
theorem boundary_majority (k : ℕ) {α : ℝ} (ha : 0 < α) :
    boundary α (majority k) =
      ((Nat.choose (2*k+1) k : ℝ) / 2^(2*k+1)) * (k+1 : ℝ)^α := by
  unfold boundary avg
  simp_rw [majority_boundary_value k ha]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, layer_card]
  have hcard : Fintype.card (Cube (2*k+1)) = 2^(2*k+1) := by
    simp only [Cube, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  ring

end NoiseStability
end
end


/- Module ReverseScalar -/
section
/-!
# The scalar reverse hypercontractive estimate

For a nonnegative pair, normalize to (1+x, 1-x). A cubic lower bound
for the difference of negative powers controls the derivative of the
desired inequality. Continuity includes the case of one vanishing entry.
-/

noncomputable section
namespace NoiseStability.Reverse

open Set

set_option maxHeartbeats 1000000

private lemma from_zero {F : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hc : ContinuousOn F (Icc 0 x)) (hz : F 0 = 0)
    (hd : ∀ t, 0 < t → t < x → ∃ D, HasDerivAt F D t ∧ 0 ≤ D) :
    0 ≤ F x := by
  have hdiff : DifferentiableOn ℝ F (interior (Icc 0 x)) := by
    rw [interior_Icc]
    intro t ht
    obtain ⟨_, h, _⟩ := hd t ht.1 ht.2
    exact h.differentiableAt.differentiableWithinAt
  have hpos : ∀ t ∈ interior (Icc 0 x), 0 ≤ deriv F t := by
    rw [interior_Icc]
    intro t ht
    obtain ⟨_, h, hp⟩ := hd t ht.1 ht.2
    exact h.deriv.symm ▸ hp
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc hdiff hpos
  exact hz ▸ hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx

private lemma second_bound {d x : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) (hx' : x < 1) :
    2 * (1 + x^2) ≤ (1-x)^(-d-1) + (1+x)^(-d-1) := by
  have hu : 0 < 1-x := by linarith
  have hv : 0 < 1+x := by linarith
  have hab := Real.rpow_le_rpow_of_nonpos hu (show 1-x ≤ 1+x by linarith) (neg_nonpos.mpr hd)
  have hp : 1 ≤ (1-x)^(-d) * (1+x)^(-d) := by
    rw [← Real.mul_rpow hu.le hv.le]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (mul_pos hu hv)
      (by nlinarith [sq_nonneg x]) (neg_nonpos.mpr hd)
  have hs : 2 ≤ (1-x)^(-d) + (1+x)^(-d) := by
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    nlinarith only [hp, sq_nonneg ((1-x)^(-d) - (1+x)^(-d))]
  rw [Real.rpow_sub_one hu.ne', Real.rpow_sub_one hv.ne']
  field_simp
  rw [le_div_iff₀ (mul_pos hu hv)]
  nlinarith only [hs, mul_nonneg hx (sub_nonneg.mpr hab), sq_nonneg (x^2)]

private lemma cubic_bound {d x : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) (hx' : x < 1) :
    2*d*(x+x^3/3) ≤ (1-x)^(-d) - (1+x)^(-d) := by
  apply sub_nonneg.mp
  apply from_zero (F := fun t => (1-t)^(-d) - (1+t)^(-d) - 2*d*(t+t^3/3)) hx
  · have hu : ContinuousOn (fun t : ℝ => (1-t)^(-d)) (Icc 0 x) :=
      (continuousOn_const.sub (continuousOn_id' _)).rpow_const
        (fun t ht => Or.inl (by dsimp; linarith [ht.2]))
    have hv : ContinuousOn (fun t : ℝ => (1+t)^(-d)) (Icc 0 x) :=
      (continuousOn_const.add (continuousOn_id' _)).rpow_const
        (fun t ht => Or.inl (by dsimp; linarith [ht.1]))
    exact (hu.sub hv).sub (by fun_prop)
  · simp
  intro t ht htx
  have hu := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := -d)
    (Or.inl (by dsimp; linarith))
  have hv := ((hasDerivAt_id' t).const_add 1).rpow_const (p := -d)
    (Or.inl (by dsimp; linarith))
  have hw := ((hasDerivAt_id' t).add ((hasDerivAt_pow 3 t).div_const 3)).const_mul (2*d)
  refine ⟨_, (hu.sub hv).sub hw, ?_⟩
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_left (second_bound hd ht.le (htx.trans hx')) hd]

private lemma root_bound {d x s : ℝ} (hd : d ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hs : 0 < s) (hs' : s ≤ 1) (hsq : 1 - x^2/4 ≤ s^2) :
    ((1+s)/2)^(-d) / s ≤ 1 + x^2/3 := by
  have hL : 0 < (1+s)/2 := by positivity
  have hpow : ((1+s)/2)^(-d) ≤ s⁻¹ := by
    calc
      _ ≤ ((1+s)/2)^(-1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hL (by linarith) (by linarith)
      _ = ((1+s)/2)⁻¹ := by rw [Real.rpow_neg hL.le, Real.rpow_one]
      _ ≤ s⁻¹ := (inv_le_inv₀ hL hs).mpr (by linarith)
  refine (div_le_div_of_nonneg_right hpow hs.le).trans ?_
  rw [div_le_iff₀ hs, ← one_div, div_le_iff₀ hs]
  have hx2 : x^2 ≤ 1 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 1+x^2/3 by positivity),
    mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx2)]

private lemma slope_bound {ρ x : ℝ} (hr : ρ^2 ≤ 1/4) (hx : 0 ≤ x) (hx' : x < 1) :
    2*(ρ^2/2)*x*(((1+Real.sqrt (1-ρ^2*x^2))/2)^(-(ρ^2/2)) / Real.sqrt (1-ρ^2*x^2))
      ≤ (1-x)^(-(ρ^2/2)) - (1+x)^(-(ρ^2/2)) := by
  have hlow : 1-x^2/4 ≤ 1-ρ^2*x^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg x)]
  have hpos : 0 < 1-ρ^2*x^2 := by nlinarith
  have hs := Real.sqrt_pos.mpr hpos
  have hs' : Real.sqrt (1-ρ^2*x^2) ≤ 1 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    nlinarith only [mul_nonneg (sq_nonneg ρ) (sq_nonneg x)]
  have hs2 := hlow.trans_eq (Real.sq_sqrt hpos.le).symm
  have hu := root_bound (show ρ^2/2 ≤ 1 by linarith) hx hx'.le hs hs' hs2
  refine le_trans ?_ (cubic_bound (d := ρ^2/2) (by positivity) hx hx')
  convert mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*(ρ^2/2)*x by positivity) using 1
  ring

private lemma normalized {ρ x : ℝ} (hr : ρ^2 ≤ 1/4) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ((1+x)^(1-ρ^2/2:ℝ) + (1-x)^(1-ρ^2/2:ℝ))/2 ≤
      ((1+Real.sqrt (1-ρ^2*x^2))/2)^(1-ρ^2/2:ℝ) := by
  let p := 1-ρ^2/2
  have hp : 0 < p := by unfold p; linarith
  apply sub_nonneg.mp
  apply from_zero (F := fun t => ((1+Real.sqrt (1-ρ^2*t^2))/2)^p -
      ((1+t)^p + (1-t)^p)/2) hx
  · have hc : Continuous (fun t : ℝ => ((1+Real.sqrt (1-ρ^2*t^2))/2)^p) :=
      Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hp.le)
    have ha : Continuous (fun t : ℝ => (1+t)^p) :=
      Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hp.le)
    have hb : Continuous (fun t : ℝ => (1-t)^p) :=
      Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hp.le)
    exact (hc.sub ((ha.add hb).div_const 2)).continuousOn
  · norm_num
  intro t ht htx
  have ht' := htx.trans_le hx'
  have hpos : 0 < 1-ρ^2*t^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg t)]
  have hroot := (((hasDerivAt_pow 2 t).const_mul (ρ^2)).const_sub 1).sqrt hpos.ne'
  have hL := ((hroot.const_add 1).div_const 2).rpow_const (p := p)
    (Or.inl (by dsimp; positivity))
  have hu := ((hasDerivAt_id' t).const_add 1).rpow_const (p := p)
    (Or.inl (by dsimp; linarith))
  have hv := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := p)
    (Or.inl (by dsimp; linarith))
  refine ⟨_, hL.sub ((hu.add hv).div_const 2), ?_⟩
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, show p - 1 = -(ρ^2/2) by unfold p; ring]
  have hs := slope_bound hr ht.le ht'
  convert mul_nonneg (show 0 ≤ p/2 by positivity) (sub_nonneg.mpr hs) using 1
  ring

private lemma mixed_sq {ρ a b m x : ℝ}
    (hm : 0 ≤ m) (ha : a = m*(1+x)) (hb : b = m*(1-x))
    (hu : 0 ≤ (1+ρ)/2*a + (1-ρ)/2*b)
    (hv : 0 ≤ (1-ρ)/2*a + (1+ρ)/2*b) :
    ((Real.sqrt ((1+ρ)/2*a + (1-ρ)/2*b) + Real.sqrt ((1-ρ)/2*a + (1+ρ)/2*b))/2)^2 =
      m*((1+Real.sqrt (1-ρ^2*x^2))/2) := by
  let u := (1+ρ)/2*a + (1-ρ)/2*b
  let v := (1-ρ)/2*a + (1+ρ)/2*b
  have hsum : u+v = 2*m := by unfold u v; rw [ha, hb]; ring
  have hmul : u*v = m^2 * (1-ρ^2*x^2) := by unfold u v; rw [ha, hb]; ring
  have hroot : Real.sqrt u * Real.sqrt v = m*Real.sqrt (1-ρ^2*x^2) := by
    rw [← Real.sqrt_mul hu, hmul, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm]
  calc
    _ = ((Real.sqrt u)^2 + (Real.sqrt v)^2 + 2*(Real.sqrt u * Real.sqrt v))/4 := by
      change ((Real.sqrt u + Real.sqrt v)/2)^2 = _
      ring
    _ = _ := by rw [Real.sq_sqrt hu, Real.sq_sqrt hv, hroot, hsum]; ring

private lemma ordered_pair {ρ a b : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1/2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : b ≤ a) :
    ((a^(1-ρ^2/2:ℝ) + b^(1-ρ^2/2:ℝ))/2)^(1/(2*(1-ρ^2/2)):ℝ) ≤
      (Real.sqrt (((1+ρ)/2)*a + ((1-ρ)/2)*b) + Real.sqrt (((1-ρ)/2)*a + ((1+ρ)/2)*b))/2 := by
  have hr' : ρ^2 ≤ 1/4 := by nlinarith
  let p := 1-ρ^2/2
  have hp : 0 < p := by unfold p; linarith
  let m := (a+b)/2
  let x := (a-b)/(a+b)
  have hm : 0 ≤ m := by unfold m; positivity
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hle) (add_nonneg ha hb)
  have hx' : x ≤ 1 := div_le_one_of_le₀ (by linarith) (add_nonneg ha hb)
  have hmx : m*x = (a-b)/2 := by
    unfold m x
    by_cases h : a+b = 0
    · rw [h, show a-b = 0 by linarith]
      norm_num
    · field_simp; ring
  have hma : a = m*(1+x) := by rw [mul_add, mul_one, hmx]; unfold m; ring
  have hmb : b = m*(1-x) := by rw [mul_sub, mul_one, hmx]; unfold m; ring
  let L := (1+Real.sqrt (1-ρ^2*x^2))/2
  have hL : 0 ≤ L := by unfold L; positivity
  have hmean : (a^p + b^p)/2 ≤ (m*L)^p := by
    rw [hma, hmb, Real.mul_rpow hm (by linarith : 0 ≤ 1+x),
      Real.mul_rpow hm (by linarith : 0 ≤ 1-x), Real.mul_rpow hm hL, ← mul_add, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (normalized hr' hx hx') (Real.rpow_nonneg hm _)
  have hρ' : 0 ≤ 1-ρ := by linarith
  have hu : 0 ≤ (1+ρ)/2*a + (1-ρ)/2*b := by positivity
  have hv : 0 ≤ (1-ρ)/2*a + (1+ρ)/2*b := by positivity
  calc
    _ ≤ ((m*L)^p)^(1/(2*p):ℝ) :=
      Real.rpow_le_rpow (by positivity) hmean (by positivity)
    _ = Real.sqrt (m*L) := by
      rw [← Real.rpow_mul (mul_nonneg hm hL), Real.sqrt_eq_rpow,
        show p*(1/(2*p)) = 1/2 by field_simp; ring]
    _ ≤ _ := (Real.sqrt_le_left (by positivity)).mpr (mixed_sq hm hma hmb hu hv).symm.le

/-- The two-point reverse hypercontractive inequality at exponents
`1 - ρ² / 2` and `1 / 2`, valid for `0 < ρ ≤ 1 / 2`. -/
theorem two_point {ρ a b : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1/2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a^(1-ρ^2/2:ℝ) + b^(1-ρ^2/2:ℝ))/2)^(1/(2*(1-ρ^2/2)):ℝ) ≤
      (Real.sqrt (((1+ρ)/2)*a + ((1-ρ)/2)*b) + Real.sqrt (((1-ρ)/2)*a + ((1+ρ)/2)*b))/2 := by
  rcases le_total b a with h | h
  · exact ordered_pair hρ hr ha hb h
  · simpa only [add_comm, add_assoc, add_left_comm] using ordered_pair hρ hr hb ha h

end NoiseStability.Reverse
end
end


/- Module Second -/
section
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
end
end


/- Module Certificates -/
section
/-!
# Section 11, integer certificates for the spline controls

This module depends only on Std and the supplied data.  It does not call the
original C++ or Python programs.  All four closed theorems at the end use
kernel reduction.  The predicates give the exact scope of the checks.

* `knotsOK` checks the endpoints, the two vanishing central combinations,
  and a strict positive central margin by squaring just once.
* `familyOK` checks a degree-six Bernstein certificate with integer
  coefficients for every control and parameter interval.  It uses the same
  lower bounds as mark 18, but skips the fine grid of the paper. For a direct
  independent replay of that grid, use `scripts/check_spline_grid.lean`.

The analytic step from the control inequalities to the real cubic spline uses
the nonnegative partition of unity property of the B-spline basis. That step,
the six-bit base enumeration and the split comparison are separate obligations.
-/

namespace NoiseStability.Certificates

def unitScale : Int := 100000000000

/-- Beginning at either end, require the first four B controls to be
proportional to (0,1,3,7) and the A controls to stay fixed. -/
def endOK : List Row → Bool
  | a :: b :: c :: d :: _ =>
      a.b == 0 && c.b == 3 * b.b && d.b == 7 * b.b &&
      b.a₁ == a.a₁ && c.a₁ == a.a₁ && d.a₁ == a.a₁ &&
      b.a₂ == a.a₂ && c.a₂ == a.a₂ && d.a₂ == a.a₂
  | _ => false

/-- If s = m/d and B(1/2) = N/J then the center test is
4 s B(1/2)^2 + 4 B(1/2) > 1.  For N,J,d,m positive this is equivalent to
B(1/2) > 1/(2(1+√(1+s))). -/
def centerOK (d m : Int) : List Row → Bool
  | a :: b :: c :: _ =>
      let N := a.b + 4 * b.b + c.b
      let J := 6 * unitScale
      a.a₁ + 4 * b.a₁ + c.a₁ == 0 &&
      a.a₂ + 4 * b.a₂ + c.a₂ == 0 &&
      decide (0 < N) && decide (d * J * J < 4 * m * N * N + 4 * d * N * J)
  | _ => false

def tableOK (d : Int) (t : Table) : Bool :=
  t.rows.length == 31 && decide (0 < t.label) &&
  endOK t.rows && endOK t.rows.reverse &&
  centerOK d t.label (t.rows.drop 14)

def kLabels : List Int :=
  [70,80,90,100,110,120,130,140,150,160,170,180,190,200,
   210,220,230,240,250,260,270,280,290,300,310,320,325]

def gLabels : List Int :=
  [15,500,1000,1500,2000,2500,3000,3500,4000,4500,5000,5500,6000,6500,7000]

def knotsOK (ts : List Table) (labels : List Int) (d : Int) : Bool :=
  decide (0 < d) && ts.map Table.label == labels && ts.all (tableOK d)

/-! ### A homogeneous certificate for the curvature factor

Write u = y, v = 1-y. A cubic below has coefficients in the order
v³, uv², u²v, u³. If k = K/100, the function Q_k of Section 11 is
`numer K / denom K`.  Products of two cubics are sextics, with the same
convention for ordering coefficients.
-/

structure Cubic where
  c₀ : Int
  c₁ : Int
  c₂ : Int
  c₃ : Int

def denom (K : Int) : Cubic :=
  let h := 100 - K
  ⟨1000000, 30000 * h, 300 * h * h, h * h * h⟩

def numer (K : Int) : Cubic :=
  let h := 100 * (100 - K)
  ⟨0, 0, 300 * h, (300 - K) * h⟩

structure Sextic where
  c₀ : Int
  c₁ : Int
  c₂ : Int
  c₃ : Int
  c₄ : Int
  c₅ : Int
  c₆ : Int

def product (x y : Cubic) : Sextic :=
  ⟨x.c₀*y.c₀,
   x.c₀*y.c₁ + x.c₁*y.c₀,
   x.c₀*y.c₂ + x.c₁*y.c₁ + x.c₂*y.c₀,
   x.c₀*y.c₃ + x.c₁*y.c₂ + x.c₂*y.c₁ + x.c₃*y.c₀,
   x.c₁*y.c₃ + x.c₂*y.c₂ + x.c₃*y.c₁,
   x.c₂*y.c₃ + x.c₃*y.c₂,
   x.c₃*y.c₃⟩

def combine (A B C : Int) (x y z : Sextic) : Sextic :=
  ⟨A*x.c₀ + B*y.c₀ + C*z.c₀,
   A*x.c₁ + B*y.c₁ + C*z.c₁,
   A*x.c₂ + B*y.c₂ + C*z.c₂,
   A*x.c₃ + B*y.c₃ + C*z.c₃,
   A*x.c₄ + B*y.c₄ + C*z.c₄,
   A*x.c₅ + B*y.c₅ + C*z.c₅,
   A*x.c₆ + B*y.c₆ + C*z.c₆⟩

def Sextic.ok (p : Sextic) : Bool :=
  decide (0 ≤ p.c₀) && decide (0 ≤ p.c₁) && decide (0 ≤ p.c₂) &&
  decide (0 ≤ p.c₃) && decide (0 ≤ p.c₄) && decide (0 ≤ p.c₅) &&
  decide (0 ≤ p.c₆)

/-- Coefficients of p(u, u+2v), the half where the first argument
of the original form is at most the second. -/
def leftHalf (p : Sextic) : Sextic :=
  ⟨64*p.c₀,
   32*(6*p.c₀+p.c₁),
   16*(15*p.c₀+5*p.c₁+p.c₂),
   8*(20*p.c₀+10*p.c₁+4*p.c₂+p.c₃),
   4*(15*p.c₀+10*p.c₁+6*p.c₂+3*p.c₃+p.c₄),
   2*(6*p.c₀+5*p.c₁+4*p.c₂+3*p.c₃+2*p.c₄+p.c₅),
   p.c₀+p.c₁+p.c₂+p.c₃+p.c₄+p.c₅+p.c₆⟩

def swap (p : Sextic) : Sextic :=
  ⟨p.c₆,p.c₅,p.c₄,p.c₃,p.c₂,p.c₁,p.c₀⟩

/-- Coefficients of p(2u+v, v). -/
def rightHalf (p : Sextic) : Sextic := swap (leftHalf (swap p))

/-- Accept only at nonnegative coefficient vectors, or after both halves
have been accepted. Exhausting the depth budget cannot give a false pass. -/
def covers : Nat → Sextic → Bool
  | 0, p => p.ok
  | n+1, p => p.ok || (covers n (leftHalf p) && covers n (rightHalf p))

/-- For common denominator J = 2*d*unitScale, check a control of
  1 + (a/J) Q_{K/100} + (b/J) Q_{H/100} ≥ bound/10⁶.
The first two cubic denominators are positive for 0 ≤ y ≤ 1. -/
def controlOK (d K H bound a b : Int) : Bool :=
  let J := 2 * d * unitScale
  let x := product (denom K) (denom H)
  let y := product (numer K) (denom H)
  let z := product (denom K) (numer H)
  covers 5 (combine (J * (1000000 - bound)) (1000000*a) (1000000*b) x y z)

/-- Three controls of s times an interpolated A, in the quadratic
Bernstein basis of the parameter interval. -/
def rowOK (test : Int → Int → Bool) (m n : Int) (x y : Row) : Bool :=
  test (2*m*x.a₁) (2*m*x.a₂) &&
  test (m*y.a₁+n*x.a₁) (m*y.a₂+n*x.a₂) &&
  test (2*n*y.a₁) (2*n*y.a₂)

def spanOK (test : Int → Int → Bool) (s t : Table) : Bool :=
  decide (s.label < t.label) && s.rows.length == 31 && t.rows.length == 31 &&
    (s.rows.zip t.rows).all (fun xy => rowOK test s.label t.label xy.1 xy.2)

def familyOK (ts : List Table) (d K H bound : Int) : Bool :=
  decide (0 < d) && decide (0 < K) && decide (K < H) && decide (H < 100) &&
    (ts.zip ts.tail).all (fun st => spanOK (controlOK d K H bound) st.1 st.2)

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

theorem k_knots : knotsOK kTables kLabels 1000 = true := by decide +kernel

theorem g_knots : knotsOK gTables gLabels 100000 = true := by decide +kernel

theorem k_coefficients : familyOK kTables 1000 30 85 108316 = true := by decide +kernel

theorem g_coefficients : familyOK gTables 100000 50 94 113888 = true := by decide +kernel

end NoiseStability.Certificates
end


/- Module Coverage -/
section
/-!
# Exact task partition and count totals in Appendix B

Equality is ordered list equality, hence also accounts for multiplicities.
Only the metadata in counts.tsv is certified. Neither a transcript of the
programs nor the signs of inequalities on their boxes follow from this fact.
-/
namespace NoiseStability.Coverage

def allowed (j : Job) : Bool :=
  match j.kind, j.prog with
  | .k, .main | .k, .kmix => true
  | .g, .mix => decide (j.a ≠ 15)
  | .g, .eff | .g, .lift | .g, .fast | .g, .slope => true
  | _, _ => false

def good (j : Job) : Bool :=
  allowed j && decide (j.first < j.stop ∧ j.stop ≤ 28 ∧ 0 < j.boxes ∧ j.boxes ≤ j.inner)

abbrev Task := Kind × Nat × Nat × Nat

def expand (j : Job) : List Task :=
  (List.range (j.stop - j.first)).map fun i => (j.kind, j.a, j.b, j.first+i)

def knotsK := (List.range 26).map (fun i => 70+10*i) ++ [325]
def knotsG := 15 :: (List.range 14).map (fun i => 500*(i+1))

def target (kind : Kind) (knots : List Nat) : List Task :=
  (knots.zip knots.tail).flatMap (fun ab =>
    (List.range 28).map (fun j => (kind, ab.1, ab.2, j)))

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem jobs_ok : jobs.all good = true := by decide +kernel

theorem totals :
    (jobs.map Job.boxes).sum = 1705959 ∧
    (jobs.map Job.inner).sum = 2055734916 := by decide +kernel

theorem partition :
    jobs.flatMap expand = target .k knotsK ++ target .g knotsG := by rfl

theorem task_count : (jobs.flatMap expand).length = 1120 := by decide +kernel

end NoiseStability.Coverage
end


/- Module CubicKernel -/
section
/-!
# Lower bound on the normalized two-point increment in Section 5
The cubic cost uses v = H₀ / y - 1 and j = 2v + v².
-/
noncomputable section
namespace NoiseStability.CubicCheck

def c (h : ℝ) := (h*(2+h))^2/2
def den (h t : ℝ) := 1-t*(1-13/5*c h)+t^2*(h*(2+h)^2/2-13/5*c h)
def num (h t : ℝ) := 2*c h*t*den h t+(c h)^2*t^2
def residue (h t : ℝ) := 2*c h*t*den h t^4-num h t*((1-t)*den h t^2+num h t)

theorem den_eq {h : ℝ} (hh : 0 < h) (t : ℝ) :
    den h t = (1-t)*(1+13/5*c h*t)+c h/h*t^2 := by
  unfold den c
  field_simp
  ring

theorem den_pos {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 < den h t := by
  rw [den_eq hh]
  have hc : 0 < c h := by unfold c; positivity
  rcases ht'.eq_or_lt with he|he
  · rw [he]
    simp only [sub_self, zero_mul, zero_add]
    positivity
  · have := sub_pos.mpr he
    positivity

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem identity (w t : ℝ) :
    residue ((30+7*w)/200) t = c ((30+7*w)/200) * t^2 * (1-t) * cert w t := by
  unfold residue num den c cert row0 row1 row2 row3 row4 row5 row6
  ring

theorem mark05 {h t : ℝ} (hh : 3/20 ≤ h) (hh' : h ≤ 37/200)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 2*c h*t*den h t^4-num h t*((1-t)*den h t^2+num h t) := by
  let w := (200*h-30)/7
  have he : (30+7*w)/200 = h := by unfold w; ring
  have hi := identity w t
  rw [he] at hi
  have hc := cert_nn (w := w) (by unfold w; linarith) (by unfold w; linarith) ht ht'
  change 0 ≤ residue h t
  rw [hi]
  have := sub_nonneg.mpr ht'
  unfold c
  positivity

theorem increment {h t v : ℝ} (hh : 3/20 ≤ h) (hh' : h ≤ 37/200)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v)
    (hj : (2*v+v^2)*(1-t+(2*v+v^2)) = 2*c h*t) :
    c h*t/den h t ≤ v := by
  have hd := den_pos (show 0 < h by linarith) ht ht'
  let d := den h t
  let u := num h t
  let z := c h*t/d
  have hd' : 0 < d := hd
  have hz : 0 ≤ z := by unfold z c; positivity
  have hfix : 2*z+z^2 = u / d^2 := by
    change 2*(c h*t/d)+(c h*t/d)^2 = (2*c h*t*d+(c h)^2*t^2)/d^2
    field_simp
    ring
  have hpoly : u*((1-t)*d^2+u) ≤ 2*c h*t*d^4 := sub_nonneg.mp (mark05 hh hh' ht ht')
  have hle : (2*z+z^2)*(1-t+(2*z+z^2)) ≤ (2*v+v^2)*(1-t+(2*v+v^2)) := by
    rw [hfix, hj]
    calc
      _ = u*((1-t)*d^2+u)/d^4 := by field_simp; ring_nf; simp
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr hpoly
  change z ≤ v
  apply le_of_not_gt
  intro hn
  have hlt : 2*v+v^2 < 2*z+z^2 := by linarith only [hn, pow_le_pow_left₀ hv hn.le 2]
  have hpos := mul_pos (sub_pos.mpr hlt)
    (show 0 < 1-t+(2*z+z^2)+(2*v+v^2) by nlinarith)
  linarith only [hpos,hle]

end NoiseStability.CubicCheck
end
end


/- Module Profiles -/
section
/-!
# Sections 4 and 5. Induction at unbalanced means

These are the induction principles, with the finite comparisons exposed
as fields. In particular the cubic estimate on the upper interval uses
the other profile in the *smaller* dimension. A comparison about all
splits is not inferred here from a finite sample.
-/
noncomputable section
namespace NoiseStability.Profiles

variable {n : ℕ} {ρ : ℝ}

def profile (ρ : ℝ) (l : ℕ) (c : ℝ) (a b : Fin l → ℝ) (m : ℝ) :=
  benchmark ρ + (m-1/2) * (c + ∑ i, a i / (m + b i))

lemma center (ρ : ℝ) (l : ℕ) (c : ℝ) (a b : Fin l → ℝ) :
    profile ρ l c a b (1/2) = benchmark ρ := by simp [profile]

def coeff (ρ m : ℝ) : ℝ := 63/100 * Real.sqrt (1-ρ^2) * (m-1/2)
def cubic (ρ : ℝ) (f : Cube n → ℝ) : ℝ :=
  avg (fun x => Real.sqrt (noise ρ f x) -
    coeff ρ (avg f) * (Real.sqrt (noise ρ f x))^3)

def upper (ρ u m : ℝ) : ℝ :=
  (1 - coeff ρ m) * m + Real.sqrt (1-ρ^2) * (1-m) * (u - 795/1000 * (1-m))

lemma cubic_center (ρ : ℝ) {f : Cube n → ℝ} (hb : Balanced f) : cubic ρ f = half ρ f := by
  unfold Balanced at hb
  simp [cubic, hb, coeff, half, score]

/-- The extra strictness is only needed at balance. -/
def Dominates (pay B m : ℝ) (f : Cube n → ℝ) : Prop :=
  B ≤ pay ∧ (m = 1/2 → pay = B → Dictator f)

/-- A permitted binary split may depend on f. A permutation of the
coordinates is allowed before forming its two children. -/
def Children (f : Cube (n+1) → ℝ) (g h : Cube n → ℝ) : Prop :=
  Boolean g ∧ Boolean h ∧ Monotone g ∧ Monotone h ∧
  avg f = (avg g + avg h)/2 ∧ avg h ≤ avg g

def Shorten (pay : {k : ℕ} → (Cube k → ℝ) → ℝ) (f : Cube (n+1) → ℝ) : Prop :=
  ∃ g : Cube n → ℝ, Boolean g ∧ Monotone g ∧ avg f = avg g ∧
    pay g = pay f ∧ (Dictator g → Dictator f)

private lemma shorter {pay : {k : ℕ} → (Cube k → ℝ) → ℝ} {f : Cube (n+1) → ℝ}
    {B : ℝ → ℝ} (h : Shorten (@pay) f)
    (ih : ∀ {g : Cube n → ℝ}, Boolean g → Monotone g →
      Dominates (pay g) (B (avg g)) (avg g) g) : Dominates (pay f) (B (avg f)) (avg f) f := by
  obtain ⟨g,hg,mg,he,hp,hd⟩ := h
  have hh := ih hg mg
  rw [he, ← hp]
  exact ⟨hh.1, fun hb eq => hd (hh.2 hb eq)⟩

/-! ## The moment comparison of Section 4 -/

structure Middle (ρ : ℝ) where
  B : ℝ → ℝ
  centered : B (1/2) = benchmark ρ
  direct : ∀ {k : ℕ} (f : Cube k → ℝ), Boolean f → Monotone f → k ≤ 5 →
    Dominates (half ρ f) (B (avg f)) (avg f) f
  tails : ∀ {k : ℕ} (f : Cube k → ℝ), Boolean f → Monotone f →
    (avg f < 6/1000 ∨ 989/1000 < avg f) → B (avg f) ≤ half ρ f
  reduce : ∀ {k : ℕ} (f : Cube (k+1) → ℝ), Boolean f → Monotone f → 5 < k+1 →
    6/1000 ≤ avg f → avg f ≤ 989/1000 →
    Shorten (fun {_} v => half ρ v) f ∨
    ∃ g h : Cube k → ℝ, Children f g h ∧
      (B (avg g) ≤ half ρ g → B (avg h) ≤ half ρ h → B (avg f) < half ρ f)

theorem mid_induction (C : Middle ρ) {f : Cube n → ℝ} (hf : Boolean f) (hm : Monotone f) :
    Dominates (half ρ f) (C.B (avg f)) (avg f) f := by
  induction n with
  | zero => exact C.direct f hf hm (by decide)
  | succ n ih =>
    by_cases hn : n+1 ≤ 5
    · exact C.direct f hf hm hn
    by_cases ht : avg f < 6/1000 ∨ 989/1000 < avg f
    · exact ⟨C.tails f hf hm ht, fun he => by rcases ht with h|h <;> linarith⟩
    push_neg at ht
    rcases C.reduce f hf hm (by omega) ht.1 ht.2 with h | ⟨g,h,⟨bg,bh,mg,mh,_,_⟩,hs⟩
    · exact shorter (B := C.B) h ih
    have hlt := hs (ih bg mg).1 (ih bh mh).1
    exact ⟨hlt.le, fun _ he => (hlt.ne he.symm).elim⟩

theorem mid (C : Middle ρ) {f : Cube n → ℝ} (hf : Boolean f) (hm : Monotone f)
    (hb : Balanced f) : SharpHalf ρ f := by
  have h := mid_induction C hf hm
  unfold Balanced at hb
  rw [hb, C.centered] at h
  exact ⟨h.1, h.2 rfl, fun hd => score_dictator _ _ hd⟩

/-! ## Simultaneous estimates in Section 5 -/

structure Cubic (ρ : ℝ) where
  B : ℝ → ℝ
  u : ℝ
  centered : B (1/2) = benchmark ρ
  cross₁ : ∀ m, 74/100 ≤ m → m ≤ 87/100 → upper ρ u m ≤ B m
  cross₂ : ∀ m, 57/64 ≤ m → m ≤ 1 → B m ≤ upper ρ u m
  small : ∀ {k : ℕ} (f : Cube k → ℝ), Boolean f → Monotone f → avg f ≤ 13/1000 →
    B (avg f) ≤ cubic ρ f
  at_one : ∀ {k : ℕ} (f : Cube k → ℝ), Boolean f → avg f = 1 →
    upper ρ u 1 ≤ cubic ρ f
  base : ∀ {k : ℕ} (f : Cube k → ℝ), Boolean f → Monotone f → k ≤ 5 →
    13/1000 ≤ avg f → avg f ≤ 57/64 → Dominates (cubic ρ f) (B (avg f)) (avg f) f
  splitP : ∀ {k : ℕ} (f : Cube (k+1) → ℝ), Boolean f → Monotone f →
    87/100 ≤ avg f → avg f < 1 →
    ∃ g h : Cube k → ℝ, Children f g h ∧
      (upper ρ u (avg g) ≤ cubic ρ g → upper ρ u (avg h) ≤ cubic ρ h →
        upper ρ u (avg f) ≤ cubic ρ f)
  splitB : ∀ {k : ℕ} (f : Cube (k+1) → ℝ), Boolean f → Monotone f →
    5 < k+1 → 13/1000 ≤ avg f → avg f ≤ 57/64 →
    Shorten (fun {_} v => cubic ρ v) f ∨
    ∃ g h : Cube k → ℝ, Children f g h ∧
      (B (avg g) ≤ cubic ρ g → B (avg h) ≤ cubic ρ h → B (avg f) < cubic ρ f)

private lemma mean_le {f : Cube n → ℝ} (hf : Boolean f) : avg f ≤ 1 :=
  (avg_mono (g := fun _ => 1) (fun x => (hf.mem x).2)).trans_eq (avg_const n 1)

theorem simultaneous (C : Cubic ρ) {f : Cube n → ℝ} (hf : Boolean f) (hm : Monotone f) :
    Dominates (cubic ρ f) (C.B (avg f)) (avg f) f ∧
    (87/100 ≤ avg f → upper ρ C.u (avg f) ≤ cubic ρ f) := by
  induction n with
  | zero =>
    have hconst : avg f = f (fun _ => false) := by
      have e : f = fun _ => f (fun _ => false) :=
        funext fun i => congrArg f (Subsingleton.elim i _)
      exact (congrArg avg e).trans (avg_const _ _)
    rcases hf (fun _ => false) with h | h
    · have hz := hconst.trans h
      exact ⟨⟨C.small f hf hm (by linarith), fun he => by linarith⟩, fun hh => by linarith⟩
    · have ho := hconst.trans h
      have hu := C.at_one f hf ho
      rw [ho]
      exact ⟨⟨(C.cross₂ _ (by norm_num) le_rfl).trans hu, fun h => by norm_num at h⟩,
        fun _ => hu⟩
  | succ n ih =>
    have hP : 87/100 ≤ avg f → upper ρ C.u (avg f) ≤ cubic ρ f := by
      intro h
      rcases (mean_le hf).eq_or_lt with he | hlt
      · rw [he]
        exact C.at_one f hf he
      obtain ⟨g,k,⟨bg,bk,mg,mk,havg,_⟩,test⟩ := C.splitP f hf hm h hlt
      have sub (v : Cube n → ℝ) (bv : Boolean v) (mv : Monotone v) (hv : 74/100 ≤ avg v) :
          upper ρ C.u (avg v) ≤ cubic ρ v := by
        rcases le_total (87/100) (avg v) with hl | hr
        · exact (ih bv mv).2 hl
        · exact (C.cross₁ _ hv hr).trans (ih bv mv).1.1
      exact test (sub g bg mg (by linarith [mean_le bk])) (sub k bk mk (by linarith [mean_le bg]))
    refine ⟨?_, hP⟩
    rcases le_total (avg f) (13/1000) with h | h
    · exact ⟨C.small f hf hm h, fun he => by linarith⟩
    rcases le_total (57/64) (avg f) with hu | hu
    · exact ⟨(C.cross₂ _ hu (mean_le hf)).trans (hP (by linarith)), fun he => by linarith⟩
    by_cases hn : n+1 ≤ 5
    · exact C.base f hf hm hn h hu
    rcases C.splitB f hf hm (by omega) h hu with h0 | ⟨g,k,⟨bg,bk,mg,mk,_,_⟩,test⟩
    · exact shorter (B := C.B) h0 (fun bg mg => (ih bg mg).1)
    have ht := test (ih bg mg).1.1 (ih bk mk).1.1
    exact ⟨ht.le, fun _ he => (ht.ne he.symm).elim⟩

theorem cubic_sharp (C : Cubic ρ) {f : Cube n → ℝ}
    (hf : Boolean f) (hm : Monotone f) (hb : Balanced f) : SharpHalf ρ f := by
  have h := (simultaneous C hf hm).1
  have he := cubic_center ρ hb
  unfold Balanced at hb
  rw [hb, C.centered, he] at h
  exact ⟨h.1, h.2 rfl, fun hd => score_dictator _ _ hd⟩

end NoiseStability.Profiles
end
end


/- Module SmallChecks -/
section
/-!
# Two exact finite checks

* Section 9. The estimate on the 37-sign layer profile is reduced to
  19 pairs of integer comparisons. These proofs use kernel reduction
  on natural numbers. The passage to arbitrary real mass is analytic.
* Section 1. Enumerating the four-cube gives the two outside degree lists
  and hence the coefficient of the asymmetry in the first variation.
-/

namespace NoiseStability.SmallChecks

/-! ## The endpoints of the 37-bit comparison -/

/-- Evaluate binomial coefficients by a single quotient. This avoids reducing
the binary recursive definition of `Nat.choose` inside the kernel. -/
private def binom (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n - k).factorial) else 0

private theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  by_cases h : k ≤ n
  · rw [binom, if_pos h, Nat.choose_eq_factorial_div_factorial h]
  · rw [binom, if_neg h, Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

private def prefixSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => prefixSum f k + f k

private theorem prefixSum_eq (f : ℕ → ℕ) (k : ℕ) :
    prefixSum f k = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp [prefixSum]
  | succ k ih => rw [prefixSum, ih, Finset.sum_range_succ]

/-- Number of words with fewer than j negative signs. -/
def mass37 (j : ℕ) := ∑ i ∈ Finset.range j, Nat.choose 37 i

/-- Integer numerator of the constant term of the j-th affine piece. -/
def offset37 (j : ℕ) := 2 * ∑ i ∈ Finset.range j, (j-i) * Nat.choose 37 i

private def left37 (j : ℕ) : ℕ := if j = 0 then 0 else Nat.choose 36 (j-1)

private def massFast (j : ℕ) := prefixSum (binom 37) j
private def offsetFast (j : ℕ) := 2 * prefixSum (fun i => (j-i) * binom 37 i) j
private def leftFast (j : ℕ) : ℕ := if j = 0 then 0 else binom 36 (j-1)

private theorem mass_eq (j : ℕ) : massFast j = mass37 j := by
  rw [massFast, prefixSum_eq, mass37]
  exact Finset.sum_congr rfl (fun i _ => binom_eq 37 i)

private theorem offset_eq (j : ℕ) : offsetFast j = offset37 j := by
  simp [offsetFast, prefixSum_eq, offset37, binom_eq]

private theorem left_eq (j : ℕ) : leftFast j = left37 j := by
  simp [leftFast, left37, binom_eq]

/-- At an endpoint with numerator a, the affine value has numerator b. -/
private abbrev EndOK (s d a b : ℕ) : Prop :=
  a ≤ 2^37 ∧ s*a + d = 37*b ∧ 10^8*b^2 ≤ 1321^2*a*(2^37-a)

set_option maxHeartbeats 4000000 in
private theorem all_endpoints : ∀ j : Fin 19,
    EndOK (37-2*j.val) (offsetFast j.val) (massFast j.val) (leftFast j.val) ∧
    EndOK (37-2*j.val) (offsetFast j.val) (massFast (j.val+1)) (binom 36 j.val) := by
  intro j
  fin_cases j <;> decide

private theorem endpoints (j : ℕ) (hj : j ≤ 18) :
    EndOK (37-2*j) (offset37 j) (mass37 j) (left37 j) ∧
    EndOK (37-2*j) (offset37 j) (mass37 (j+1)) (Nat.choose 36 j) := by
  simpa only [mass_eq, offset_eq, left_eq, binom_eq] using
    all_endpoints ⟨j, Nat.lt_succ_of_le hj⟩

/-- The exact inequality in the paragraph "Two admissible sections" of
Section 9, with a and b expressed directly using `Nat.choose`. -/
theorem layer37_integer (j : ℕ) (hj : j ≤ 18) :
    10^8 * (Nat.choose 36 j)^2 ≤
      1321^2 * (∑ i ∈ Finset.range (j+1), Nat.choose 37 i) *
        (2^37 - ∑ i ∈ Finset.range (j+1), Nat.choose 37 i) :=
  (endpoints j hj).2.2.2

noncomputable section

/-- Uniform measure up to (but excluding) layer j. -/
def knot37 (j : ℕ) : ℝ := (mass37 j : ℝ) / 2^37

/-- Formula for the affine piece of L₃₇ on the lower half of the cube. -/
def piece37 (j : ℕ) (u : ℝ) : ℝ :=
  (((37-2*j : ℕ) : ℝ) * u + (offset37 j : ℝ) / 2^37) / 37

private theorem endpoint_real {j k b : ℕ}
    (h : EndOK (37-2*j) (offset37 j) (mass37 k) b) :
    (piece37 j (knot37 k))^2 ≤ (1321/10000 : ℝ)^2 * knot37 k * (1-knot37 k) := by
  obtain ⟨ha, he, hq⟩ := h
  have he' : ((37-2*j : ℕ) : ℝ) * (mass37 k : ℝ) + (offset37 j : ℝ) = 37 * (b : ℝ) := by
    exact_mod_cast he
  have hq' : (10 : ℝ)^8 * (b : ℝ)^2 ≤
      (1321 : ℝ)^2 * (mass37 k : ℝ) * (2^37 - (mass37 k : ℝ)) := by
    have hc := (Nat.cast_le (α := ℝ)).mpr hq
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ha] at hc
    push_cast at hc
    norm_num
    exact hc
  have hv : piece37 j (knot37 k) = (b : ℝ) / 2^37 := by
    unfold piece37 knot37
    rw [← mul_div_assoc, ← add_div, he']
    ring
  rw [hv]
  unfold knot37
  convert mul_le_mul_of_nonneg_left hq' (by positivity : (0 : ℝ) ≤ 1/(10^8 * 2^74))
    using 1 <;> ring

/-- If a quadratic with nonnegative leading coefficient has nonpositive
values at the endpoints, it is nonpositive throughout the interval. -/
private theorem affine_square_bound {r d c a b t : ℝ}
    (ha : (r*a+d)^2 ≤ c^2*a*(1-a))
    (hb : (r*b+d)^2 ≤ c^2*b*(1-b)) (hat : a ≤ t) (htb : t ≤ b) :
    (r*t+d)^2 ≤ c^2*t*(1-t) := by
  rcases (hat.trans htb).eq_or_lt with h | h
  · have ht : t = a := le_antisymm (htb.trans h.ge) hat
    rwa [ht]
  let F (u : ℝ) := (r*u+d)^2 - c^2*u*(1-u)
  have hF : (b-a)*F t = (b-t)*F a + (t-a)*F b - (b-a)*((r^2+c^2)*(b-t)*(t-a)) := by
    dsimp [F]
    ring
  have hle : (b-a)*F t ≤ 0 := by
    rw [hF]
    exact sub_nonpos.mpr ((add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htb) (sub_nonpos.mpr ha))
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hat) (sub_nonpos.mpr hb))).trans
      (mul_nonneg (sub_nonneg.mpr h.le) (mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg r) (sq_nonneg c))
        (sub_nonneg.mpr htb)) (sub_nonneg.mpr hat))))
  apply le_of_not_gt
  intro hgt
  have hf : 0 < F t := sub_pos.mpr hgt
  exact (not_lt.mpr hle) (mul_pos (sub_pos.mpr h) hf)

/-- Continuous interpolation on each layer interval, including both knots. -/
theorem layer37_piece (j : ℕ) (hj : j ≤ 18) {u : ℝ}
    (hu : knot37 j ≤ u) (hu' : u ≤ knot37 (j+1)) :
    (piece37 j u)^2 ≤ (1321/10000 : ℝ)^2 * u * (1-u) := by
  let r := ((37-2*j : ℕ) : ℝ) / 37
  let d := (offset37 j : ℝ) / 2^37 / 37
  have line (x : ℝ) : piece37 j x = r*x+d := by
    dsimp [piece37, r, d]
    ring
  obtain ⟨hl, hr⟩ := endpoints j hj
  have h₁ := endpoint_real hl
  have h₂ := endpoint_real hr
  rw [line] at h₁ h₂ ⊢
  exact affine_square_bound h₁ h₂ hu hu'

private theorem knot_cover (u : ℝ) (hu : 0 ≤ u) (k : ℕ) (hk : u ≤ knot37 (k+1)) :
    ∃ j, j ≤ k ∧ knot37 j ≤ u ∧ u ≤ knot37 (j+1) := by
  induction k with
  | zero => exact ⟨0, le_rfl, by simpa [knot37, mass37] using hu, hk⟩
  | succ k ih =>
    rcases le_total u (knot37 (k+1)) with h | h
    · obtain ⟨j, hj, h₁, h₂⟩ := ih h
      exact ⟨j, Nat.le_succ_of_le hj, h₁, h₂⟩
    · exact ⟨k+1, le_rfl, h, hk⟩

/-- At every allowed mass a piece of the layer formula is applicable and
it satisfies the square-root bound used in the positive-noise induction. -/
theorem layer37 (m : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1) :
    ∃ j : ℕ, j ≤ 18 ∧ knot37 j ≤ min m (1-m) ∧ min m (1-m) ≤ knot37 (j+1) ∧
      piece37 j (min m (1-m)) ≤ (1321/10000 : ℝ) * Real.sqrt (m*(1-m)) := by
  have h19 : massFast 19 = 2^36 := by decide
  rw [mass_eq] at h19
  have hk : knot37 19 = 1/2 := by norm_num [knot37, h19]
  have hu : min m (1-m) ≤ knot37 (18+1) := by
    rw [show (18+1 : ℕ) = 19 by rfl, hk]
    rcases le_total m (1-m) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  obtain ⟨j,hj,h₁,h₂⟩ := knot_cover _ (le_min hm (sub_nonneg.mpr hm')) 18 hu
  refine ⟨j, hj, h₁, h₂, ?_⟩
  have hs := layer37_piece j hj h₁ h₂
  have he : min m (1-m) * (1-min m (1-m)) = m*(1-m) := by
    rcases le_total m (1-m) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; ring
  rw [mul_assoc, he] at hs
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hm (sub_nonneg.mpr hm'))]
  exact hs

end

/-! ## The balanced four-cube example -/

private def word (a b c d : Bool) (i : Fin 4) : Bool :=
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

private def fourEquiv : (Bool × Bool × Bool × Bool) ≃ Cube 4 where
  toFun z := word z.1 z.2.1 z.2.2.1 z.2.2.2
  invFun x := (x 0, x 1, x 2, x 3)
  left_inv := by rintro ⟨a,b,c,d⟩; rfl
  right_inv := by
    intro x
    funext i
    fin_cases i <;> rfl

/-- The usual order of binary indices, with coordinate 0 most significant. -/
def binaryCode (x : Cube 4) : ℕ :=
  8 * (x 0).toNat + 4 * (x 1).toNat + 2 * (x 2).toNat + (x 3).toNat

/-- The order matches `Fintype.sum_bool`, which visits true first. -/
private def words : List (Cube 4) :=
  [word true true true true, word true true true false,
   word true true false true, word true true false false,
   word true false true true, word true false true false,
   word true false false true, word true false false false,
   word false true true true, word false true true false,
   word false true false true, word false true false false,
   word false false true true, word false false true false,
   word false false false true, word false false false false]

private theorem words_in_order :
    words.map binaryCode = [15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0] := by decide

/-- Checking the sum identity connects the concrete enumeration to the
uniform average on `Fin 4 → Bool` used throughout the paper. -/
private theorem sum_words (g : Cube 4 → ℝ) :
    ∑ x, g x = (words.map g).sum := by
  rw [← Equiv.sum_comp fourEquiv]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, words, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
  rfl

def belongs (x : Cube 4) : Bool :=
  decide (binaryCode x ∈ ([0,7,10,11,12,13,14,15] : List ℕ))

private def bit (b : Bool) (x : Cube 4) : ℕ :=
  if belongs x = b then 1 else 0

private def degreeNat (b : Bool) (x : Cube 4) : ℕ :=
  bit b (Function.update x 0 (!(x 0))) + bit b (Function.update x 1 (!(x 1))) +
  bit b (Function.update x 2 (!(x 2))) + bit b (Function.update x 3 (!(x 3)))

private def external (b : Bool) : List (Cube 4) → List ℕ
  | [] => []
  | x :: xs =>
    if belongs x = b then external b xs else degreeNat b x :: external b xs

/-- Outside degrees in decreasing order of vertex index. With b = true
the set is A. With b = false the set is the complement. -/
def outsideDegrees (b : Bool) := external b words

set_option maxHeartbeats 600000 in
theorem four_degrees :
    outsideDegrees true = [2,3,2,2,2,2,2,1] ∧
    outsideDegrees false = [0,1,2,2,2,2,3,4] := by decide

/-- The sorted lists as printed in the paper. -/
theorem four_degrees_sorted :
    (outsideDegrees true).insertionSort (· ≤ ·) = [1,2,2,2,2,2,2,3] ∧
    (outsideDegrees false).insertionSort (· ≤ ·) = [0,1,2,2,2,2,3,4] := by
  rw [four_degrees.1, four_degrees.2]
  decide

noncomputable section

def four (b : Bool) (x : Cube 4) : ℝ := (bit b x : ℝ)

theorem four_boolean (b : Bool) : Boolean (four b) := by
  intro x
  by_cases h : belongs x = b <;> simp [four, bit, h]

theorem four_complement : four false = fun x => 1 - four true x := by
  funext x
  cases h : belongs x <;> simp [four, bit, h]

private theorem four_card : (Fintype.card (Cube 4) : ℝ) = 16 := by
  norm_num [Cube, Fintype.card_fun]

theorem four_balanced (b : Bool) : Balanced (four b) := by
  have h : (words.map (bit b)).sum = 8 := by cases b <;> decide
  have cast : ∀ xs : List (Cube 4), (xs.map (four b)).sum =
      ((xs.map (bit b)).sum : ℝ) := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Nat.cast_add]
      rfl
  unfold Balanced avg
  rw [sum_words, cast, h, four_card]
  norm_num

private theorem degree_cast (b : Bool) (x : Cube 4) :
    degree (four b) x = (degreeNat b x : ℝ) := by
  rw [degree, Fin.sum_univ_four]
  simp only [degreeNat, four, Nat.cast_add]

private theorem external_sum (b : Bool) (φ : ℝ → ℝ) (xs : List (Cube 4)) :
    (xs.map (fun x => if four b x = 0 then φ (degree (four b) x) else 0)).sum =
      ((external b xs).map (fun n : ℕ => φ n)).sum := by
  induction xs with
  | nil => simp [external]
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    by_cases h : belongs x = b
    · have h₁ : four b x = 1 := by simp [four, bit, h]
      simp [external, h, h₁]
    · have h₀ : four b x = 0 := by simp [four, bit, h]
      simp [external, h, h₀, degree_cast]

theorem four_boundary (b : Bool) (α : ℝ) :
    boundary α (four b) =
      ((outsideDegrees b).map (fun n : ℕ => (n : ℝ)^α)).sum / 16 := by
  unfold boundary avg outsideDegrees
  rw [sum_words, four_card]
  exact congrArg (fun z : ℝ => z / 16) (external_sum b (fun t => t^α) words)

/-- The two leading terms differ by (√2−1)/8. -/
theorem four_coefficient :
    boundary (1/2) (four true) - boundary (1/2) (four false) =
      (Real.sqrt 2 - 1)/8 := by
  rw [four_boundary, four_boundary, four_degrees.1, four_degrees.2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ← Real.sqrt_eq_rpow]
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [hs]
  ring

open Filter Set
open scoped Topology

/-- The asymmetry at order √p for the *actual* noise operator. -/
theorem four_asymmetry :
    Tendsto (fun p : ℝ =>
      (half (1-2*p) (four true) - half (1-2*p) (four false)) / Real.sqrt p)
      (𝓝[>] 0) (𝓝 ((Real.sqrt 2 - 1)/8)) := by
  have h (b : Bool) := first_variation (four_boolean b)
    (show (0 : ℝ) < 1/2 by norm_num) (show (1 : ℝ)/2 < 1 by norm_num)
  have hb (b : Bool) : avg (four b) = 1/2 := four_balanced b
  have hs : (fun t : ℝ => t ^ ((1:ℝ)/2)) = Real.sqrt := by
    funext t
    exact (Real.sqrt_eq_rpow t).symm
  have hd := (h true).sub (h false)
  rw [four_coefficient] at hd
  refine hd.congr' ?_
  filter_upwards with p
  dsimp only [half]
  rw [hs, hb, hb, ← Real.sqrt_eq_rpow p]
  ring

end
end NoiseStability.SmallChecks
end


/- Module Sharpness -/
section
/-!
# Sharpness below order one half

The manuscript uses an asymptotic equivalent. Here a simple bound obtained
from the binomial recurrence suffices, so Stirling's formula is not needed.
-/
noncomputable section
namespace NoiseStability
open Filter Topology

/-- Square the central binomial coefficient to avoid a square root in the induction. -/
theorem central_square_bound (k : ℕ) :
    (Nat.centralBinom k : ℝ)^2 * (k+1 : ℝ) ≤ (4^k : ℝ)^2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk := Nat.succ_mul_centralBinom_succ k
    have he : ((k:ℝ)+1) * (Nat.centralBinom (k+1) : ℝ) =
        2 * (2*(k:ℝ)+1) * (Nat.centralBinom k : ℝ) := by exact_mod_cast hk
    have hpos : 0 < ((k:ℝ)+1)^2 := by positivity
    have haux : (2*(2*(k:ℝ)+1))^2 * ((k:ℝ)+2) ≤ 16*((k:ℝ)+1)^3 := by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    push_cast
    apply le_of_mul_le_mul_left _ hpos
    calc
      _ = (((k:ℝ)+1) * (Nat.centralBinom (k+1) : ℝ))^2 * (k+2:ℝ) := by ring
      _ = (2*(2*(k:ℝ)+1))^2 * (k+2:ℝ) * (Nat.centralBinom k : ℝ)^2 := by rw [he]; ring
      _ ≤ 16*((k:ℝ)+1)^3 * (Nat.centralBinom k : ℝ)^2 :=
        mul_le_mul_of_nonneg_right haux (sq_nonneg _)
      _ = 16*((k:ℝ)+1)^2 * ((Nat.centralBinom k : ℝ)^2 * (k+1:ℝ)) := by ring
      _ ≤ 16*((k:ℝ)+1)^2 * (4^k:ℝ)^2 :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by rw [pow_succ (4:ℝ) k]; ring

theorem odd_layer_bound (k : ℕ) :
    ((Nat.choose (2*k+1) k : ℝ) / 2^(2*k+1)) * Real.sqrt (k+1:ℝ) ≤ 1 := by
  have hc : Nat.choose (2*k+1) k ≤ 2 * Nat.centralBinom k := by
    cases k with
    | zero => decide
    | succ l =>
      rw [Nat.choose_succ_succ', two_mul (Nat.centralBinom (l+1))]
      exact Nat.add_le_add (Nat.choose_le_centralBinom _ _) (Nat.choose_le_centralBinom _ _)
  have hc' : (Nat.choose (2*k+1) k : ℝ) ≤ 2 * (Nat.centralBinom k : ℝ) := by
    exact_mod_cast hc
  have hsq : (Nat.centralBinom k : ℝ) * Real.sqrt (k+1:ℝ) ≤ (4:ℝ)^k := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact central_square_bound k
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
  calc
    _ ≤ (2 * (Nat.centralBinom k : ℝ)) * Real.sqrt (k+1:ℝ) :=
        mul_le_mul_of_nonneg_right hc' (Real.sqrt_nonneg _)
    _ ≤ 2 * (4:ℝ)^k := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = _ := by rw [pow_succ (2:ℝ), pow_mul]; norm_num; ring

theorem small_majority_boundary {α : ℝ} (ha : 0 < α) (ha' : α < 1/2) :
    ∃ k : ℕ, boundary α (majority k) < 1/2 := by
  have ht := tendsto_rpow_neg_atTop (y := 1/2 - α) (by linarith)
  obtain ⟨x, hx⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨k, hk⟩ := exists_nat_gt x
  have hpos : 0 < (k+1:ℝ) := by positivity
  have he : (k+1:ℝ) ^ (-(1/2 - α)) < 1/2 := hx (k+1) (by linarith)
  rw [neg_sub, Real.rpow_sub hpos, ← Real.sqrt_eq_rpow] at he
  refine ⟨k, ?_⟩
  rw [boundary_majority k ha]
  calc
    _ = (((Nat.choose (2*k+1) k : ℝ) / 2^(2*k+1)) * Real.sqrt (k+1:ℝ)) *
          ((k+1:ℝ)^α / Real.sqrt (k+1:ℝ)) := by
          have hn := (Real.sqrt_pos.2 hpos).ne'
          field_simp; ring
    _ ≤ 1 * ((k+1:ℝ)^α / Real.sqrt (k+1:ℝ)) :=
      mul_le_mul_of_nonneg_right (odd_layer_bound k) (by positivity)
    _ < _ := by simpa only [one_mul] using he

theorem boundary_coordinate {n : ℕ} (i : Fin n) (b : Bool) (α : ℝ) :
    boundary α (coordinate i b) = 1/2 := by
  have he : (fun x => if coordinate i b x = 0 then degree (coordinate i b) x ^ α else (0 : ℝ))
      = (fun x => 1 - coordinate i b x) := by
    funext x
    by_cases hx : x i = b
    · simp [coordinate, hx]
    have hflip : (!x i) = b := by
      cases h : x i <;> cases b <;> simp_all
    have hd : degree (coordinate i b) x = 1 := by
      unfold degree
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp [coordinate, hflip]
      · intro j _ hj
        simp [coordinate, Function.update_of_ne (Ne.symm hj), hx]
    simp [hd, coordinate, hx]
  unfold boundary
  have hm : avg (coordinate i b) = 1/2 := coordinate_balanced i b
  rw [he, avg_sub, avg_const, hm]
  norm_num

/-- The sharpness assertion of Theorem 1, in the flip parameter p. -/
theorem sharpness {α : ℝ} (ha : 0 < α) (ha' : α < 1/2) :
    ∃ k : ℕ, Boolean (majority k) ∧ Balanced (majority k) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℝ, 0 < p → p < ε →
        score (fun t => t ^ α) (1-2*p) (majority k) <
          target (fun t => t ^ α) (1-2*p) := by
  obtain ⟨k,hk⟩ := small_majority_boundary ha ha'
  let i : Fin 1 := 0
  let d := coordinate i true
  have hu := first_variation (majority_boolean k) ha (by linarith)
  have hv := first_variation (coordinate_boolean i true) ha (by linarith)
  rw [boundary_coordinate] at hv
  obtain ⟨c, hc, hc'⟩ := exists_between hk
  have hlt : ∀ᶠ p : ℝ in 𝓝[>] 0,
      score (fun t => t ^ α) (1-2*p) (majority k) < target (fun t => t ^ α) (1-2*p) := by
    filter_upwards [hu.eventually (gt_mem_nhds hc), hv.eventually (lt_mem_nhds hc'),
      self_mem_nhdsWithin] with p hp hq hp0
    have hp' : 0 < p := hp0
    have h : (score (fun t => t ^ α) (1-2*p) (majority k) - avg (majority k)) / p^α <
        (score (fun t => t ^ α) (1-2*p) d - avg d) / p^α := lt_trans hp hq
    have hmb : avg (majority k) = 1/2 := majority_balanced k
    have hdb : avg d = 1/2 := coordinate_balanced _ _
    have hdd : Dictator d := coordinate_dictator _ _
    rw [hmb, hdb, score_dictator _ _ hdd] at h
    exact (sub_lt_sub_iff_right _).1 ((div_lt_div_iff_of_pos_right (by positivity : 0 < p^α)).1 h)
  obtain ⟨ε,hε,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hlt
  exact ⟨k, majority_boolean k, majority_balanced k, ε, hε, fun p hp hp' => hsub ⟨hp,hp'⟩⟩

end NoiseStability
end
end


/- Module Bridge -/
section
/-!
# Dimension induction for the intermediate-noise theorem

The hypotheses in `Certificate` are the compression, profile, small-cube,
structural and numerical obligations for a fixed correlation. No field
assumes the conclusion in dimensions larger than six. Theorem `theorem8`
derives the sharp half-order conclusion and its rigidity from such a
certificate.

Coordinates are ordered with the least significant one first, so the
sections here are formed using `Second.prepend`. A dummy first coordinate
is allowed. No assertion about finite-precision computations is used.
-/

noncomputable section

namespace NoiseStability.Bridge

open Second (prepend)
open Split (Profiles Params)

variable {n : ℕ} {ρ : ℝ}

def s (ρ : ℝ) : ℝ := Real.sqrt (1 - ρ ^ 2)

def flip (ρ : ℝ) : ℝ := (1 - ρ) / 2

def state (ρ m x K Q : ℝ) : Params := ⟨s ρ, m, x, K, Q⟩

def upper (f : Cube (n+1) → ℝ) : Cube n → ℝ := fun y => f (prepend true y)

def lower (f : Cube (n+1) → ℝ) : Cube n → ℝ := fun y => f (prepend false y)

def width (f : Cube (n+1) → ℝ) : ℝ := (avg (upper f) - avg (lower f)) / 2

def delta (ρ : ℝ) (P : Profiles) : ℝ := P.B (1/2) - Split.center (s ρ)

def bound (ρ : ℝ) (P : Profiles) (m : ℝ) : ℝ := s ρ * (P.B m - delta ρ P)

def value (ρ : ℝ) (P : Profiles) (m t : ℝ) : ℝ :=
  Split.cost (state ρ 0 0 0 0) P m (Real.sqrt t)

def payment (ρ : ℝ) (P : Profiles) (f : Cube n → ℝ) : ℝ :=
  avg (fun y => value ρ P (avg f) (noise ρ f y))

/-- Inequality (68) and the implication needed for rigidity. -/
def Good (ρ : ℝ) (P : Profiles) (f : Cube n → ℝ) : Prop :=
  bound ρ P (avg f) ≤ payment ρ P f ∧
    (payment ρ P f = bound ρ P (avg f) → Dictator f)

def cap7 (m : ℝ) : ℝ :=
  let u := min m (1 - m)
  min (7*u) (min (5*u + 2/128) (min (3*u + 18/128) (u + 76/128))) / 7

def Extra (small : Bool) (m x : ℝ) : Prop :=
  small = true →
    (55/100 ≤ m → m ≤ 63/100 → x ≤ 9/100) ∧
    (63/100 ≤ m → m ≤ 85/100 → x ≤ 75/1000) ∧
    (86/100 ≤ m → m ≤ 91/100 → x ≤ 55/1000)

def Guard (small : Bool) (m x : ℝ) : Prop := x ≤ cap7 m ∧ Extra small m x

/-! ## The least first-level coefficient -/

def sign (b : Bool) : ℝ := if b then 1 else -1

def Least (f : Cube (n+1) → ℝ) : Prop :=
  ∀ i : Fin (n+1), width f ≤ avg (fun y => f y * sign (y i))

def exchange (i j : Fin n) (y : Cube n) : Cube n := fun k => y (Equiv.swap i j k)

@[simp] theorem exchange_left (i j : Fin n) (y : Cube n) : exchange i j y i = y j := by
  simp [exchange]

@[simp] theorem exchange_right (i j : Fin n) (y : Cube n) : exchange i j y j = y i := by
  simp [exchange]

@[simp] theorem exchange_twice (i j : Fin n) (y : Cube n) :
    exchange i j (exchange i j y) = y := by
  funext k
  simp only [exchange, Equiv.swap_apply_self]

def transposition (i j : Fin n) : Cube n ≃ Cube n where
  toFun := exchange i j
  invFun := exchange i j
  left_inv := exchange_twice i j
  right_inv := exchange_twice i j

theorem avg_exchange (i j : Fin n) (f : Cube n → ℝ) :
    avg (fun y => f (exchange i j y)) = avg f := by
  unfold avg
  rw [show (∑ y, f (exchange i j y)) = ∑ y, f y from (transposition i j).sum_comp f]

/-- Larger indices correspond to more influential coordinates. -/
def Shifted (f : Cube n → ℝ) : Prop :=
  ∀ i j : Fin n, i < j → ∀ y : Cube n,
    y i = true → y j = false → f y ≤ f (exchange i j y)

/-! ## Compression by a transposition

The same strict pairing lemma is used for two purposes. It shows that the
preferred posterior increases, and that every nontrivial sorting move
increases the finite rank used to select a shifted representative. -/

namespace Shift

variable {f : Cube n → ℝ} {i j : Fin n}

theorem fixed (y : Cube n) (h : y i = y j) : exchange i j y = y := by
  funext k
  by_cases hi : k = i
  · subst k
    exact (exchange_left i j y).trans h.symm
  by_cases hj : k = j
  · subst k
    exact (exchange_right i j y).trans h
  simp only [exchange, Equiv.swap_apply_of_ne_of_ne hi hj]

def sort (i j : Fin n) (f : Cube n → ℝ) (y : Cube n) : ℝ :=
  if y j then max (f y) (f (exchange i j y)) else min (f y) (f (exchange i j y))

theorem boolean (i j : Fin n) (hf : Boolean f) : Boolean (sort i j f) := by
  intro y
  have h : sort i j f y = f y ∨ sort i j f y = f (exchange i j y) := by
    unfold sort
    split
    · exact max_choice _ _
    · exact min_choice _ _
  rcases h with h | h <;> rw [h] <;> exact hf _

theorem monotone (i j : Fin n) (hf : Monotone f) : Monotone (sort i j f) := by
  intro x y hxy
  have he := hf (show exchange i j x ≤ exchange i j y from fun k => hxy _)
  unfold sort
  cases hx : x j <;> cases hy : y j
  · exact min_le_min (hf hxy) he
  · exact (min_le_left _ _).trans ((hf hxy).trans (le_max_left _ _))
  · have h := hxy j
    rw [hx,hy] at h
    exact False.elim ((by decide : ¬true ≤ false) h)
  · exact max_le_max (hf hxy) he

theorem sort_exchange (i j : Fin n) (f : Cube n → ℝ) :
    sort i j (fun y => f (exchange i j y)) = sort i j f := by
  funext y
  simp only [sort, exchange_twice, max_comm (f (exchange i j y)) (f y),
    min_comm (f (exchange i j y)) (f y)]

theorem sort_pair (i j : Fin n) (f : Cube n → ℝ) (y : Cube n) :
    sort i j f y + sort i j f (exchange i j y) = f y + f (exchange i j y) := by
  by_cases h : y i = y j
  · simp [sort, fixed y h, h]
  cases hi : y i <;> cases hj : y j <;> simp [hi,hj] at h
  all_goals
    rcases le_total (f y) (f (exchange i j y)) with ht | ht <;>
      simp [sort, hi, hj, min_eq_left ht, min_eq_right ht,
        max_eq_left ht, max_eq_right ht, add_comm]

theorem avg_pair (i j : Fin n) (g : Cube n → ℝ) :
    avg (fun y => g y + g (exchange i j y)) = 2 * avg g := by
  rw [avg_add, avg_exchange, two_mul]

theorem avg_sort (i j : Fin n) (f : Cube n → ℝ) : avg (sort i j f) = avg f := by
  have he := congrArg avg (funext (sort_pair i j f))
  rw [avg_pair, avg_pair] at he
  linarith only [he]

private theorem gain (i j : Fin n) (f w : Cube n → ℝ) :
    2 * ((∑ y, w y * sort i j f y) - ∑ y, w y * f y) =
      ∑ y, (w y - w (exchange i j y)) * (sort i j f y - f y) := by
  let J := fun y => w y * (sort i j f y - f y)
  calc
    _ = ∑ y, (J y + J (exchange i j y)) := by
      rw [Finset.sum_add_distrib, show (∑ y, J (exchange i j y)) = ∑ y, J y
        from (transposition i j).sum_comp J]
      simp only [J, mul_sub, Finset.sum_sub_distrib]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      have h : sort i j f (exchange i j y) - f (exchange i j y) =
          -(sort i j f y - f y) := by linarith only [sort_pair i j f y]
      dsimp only [J]
      rw [h]
      ring

theorem gain_strict (hs : sort i j f ≠ f) (w : Cube n → ℝ)
    (hw : ∀ y, y i = false → y j = true → w (exchange i j y) < w y) :
    (∑ y, w y * f y) < ∑ y, w y * sort i j f y := by
  have hp (y : Cube n) (hy : sort i j f y ≠ f y) :
      0 < (w y - w (exchange i j y)) * (sort i j f y - f y) := by
    have hn : y i ≠ y j := by
      intro h
      exact hy (by simp [sort, fixed y h, h])
    cases hi : y i <;> cases hj : y j <;> simp [hi,hj] at hn
    · have hu : f y ≤ sort i j f y := by
        simp only [sort, hj, ↓reduceIte]
        exact le_max_left _ _
      exact mul_pos (sub_pos.mpr (hw y hi hj))
        (sub_pos.mpr (lt_of_le_of_ne hu (Ne.symm hy)))
    · have hw' := hw (exchange i j y) (by simp [hj]) (by simp [hi])
      rw [exchange_twice] at hw'
      have hl : sort i j f y ≤ f y := by
        simp only [sort, hj, Bool.false_eq_true, ↓reduceIte]
        exact min_le_left _ _
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hw') (sub_neg.mpr (lt_of_le_of_ne hl hy))
  have hd : ∃ y, sort i j f y ≠ f y := by
    by_contra! hh
    exact hs (funext hh)
  obtain ⟨y,hy⟩ := hd
  have hsum : 0 < 2 * ((∑ y, w y * sort i j f y) - ∑ y, w y * f y) := by
    rw [gain]
    refine Finset.sum_pos' ?_ ⟨y, Finset.mem_univ _, hp y hy⟩
    intro z _
    by_cases hz : sort i j f z = f z
    · simp [hz]
    · exact (hp z hz).le
  linarith only [hsum]

theorem weight_exchange (ρ : ℝ) (i j : Fin n) (x y : Cube n) :
    weight ρ (exchange i j x) (exchange i j y) = weight ρ x y :=
  Equiv.prod_comp (Equiv.swap i j) (fun k => bitWeight ρ (x k) (y k))

theorem weight_strict (hρ : 0 < ρ) (hρ' : ρ < 1) (hij : i < j)
    (x y : Cube n) (hxi : x i = false) (hxj : x j = true)
    (hyi : y i = false) (hyj : y j = true) :
    weight ρ x (exchange i j y) < weight ρ x y := by
  let U := (Finset.univ.erase i).erase j
  let P := ∏ k ∈ U, bitWeight ρ (x k) (y k)
  have hp : 0 < P := by
    apply Finset.prod_pos
    intro k _
    unfold bitWeight
    split <;> linarith
  have he : (∏ k ∈ U, bitWeight ρ (x k) (exchange i j y k)) = P := by
    apply Finset.prod_congr rfl
    intro k hk
    obtain ⟨hkj,hki,_⟩ := (show k ≠ j ∧ k ≠ i ∧ k ∈ Finset.univ by
      simpa only [U,Finset.mem_erase] using hk)
    simp only [exchange, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have decomp (z : Cube n) : weight ρ x z =
      bitWeight ρ (x i) (z i) * bitWeight ρ (x j) (z j) *
        ∏ k ∈ U, bitWeight ρ (x k) (z k) := by
    have hj : j ∈ (Finset.univ.erase i) := Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ _⟩
    unfold U weight
    rw [mul_assoc, Finset.mul_prod_erase _ (fun k => bitWeight ρ (x k) (z k)) hj,
      Finset.mul_prod_erase _ (fun k => bitWeight ρ (x k) (z k)) (Finset.mem_univ i)]
  rw [decomp, decomp y, he]
  apply mul_lt_mul_of_pos_right _ hp
  simp [bitWeight, hxi,hxj,hyi,hyj]
  linarith only [hρ]

theorem noise_exchange (ρ : ℝ) (i j : Fin n) (f : Cube n → ℝ) (x : Cube n) :
    noise ρ (fun y => f (exchange i j y)) x = noise ρ f (exchange i j x) := by
  calc
    _ = ∑ y, weight ρ (exchange i j x) (exchange i j y) * f (exchange i j y) := by
      simp only [noise,weight_exchange]
    _ = _ := (transposition i j).sum_comp (fun y => weight ρ (exchange i j x) y * f y)

theorem half_exchange (ρ : ℝ) (i j : Fin n) (f : Cube n → ℝ) :
    half ρ (fun y => f (exchange i j y)) = half ρ f := by
  unfold half score
  simp only [noise_exchange]
  exact avg_exchange i j (fun x => Real.sqrt (noise ρ f x))

theorem noise_pair (ρ : ℝ) (i j : Fin n) (f : Cube n → ℝ) (x : Cube n) :
    noise ρ (sort i j f) x + noise ρ (sort i j f) (exchange i j x) =
      noise ρ f x + noise ρ f (exchange i j x) := by
  rw [← noise_exchange ρ i j (sort i j f) x, ← noise_exchange ρ i j f x]
  simp only [noise, ← Finset.sum_add_distrib, ← mul_add, sort_pair]

theorem strict (hρ : 0 < ρ) (hρ' : ρ < 1) (hij : i < j) (hf : Boolean f)
    (hs : sort i j f ≠ f) (hr : sort i j f ≠ fun y => f (exchange i j y)) :
    half ρ (sort i j f) < half ρ f := by
  let a := fun x => Real.sqrt (noise ρ (sort i j f) x)
  let b := fun x => Real.sqrt (noise ρ f x)
  have ha := noise_mem (show -1 ≤ ρ by linarith) hρ'.le (boolean i j hf).mem
  have hb := noise_mem (show -1 ≤ ρ by linarith) hρ'.le hf.mem
  have hp (x : Cube n) (hi : x i = false) (hj : x j = true) :
      a x + a (exchange i j x) < b x + b (exchange i j x) := by
    have hw := fun y => weight_strict hρ hρ' hij x y hi hj
    have h₁ : noise ρ f x < noise ρ (sort i j f) x :=
      gain_strict hs (weight ρ x) hw
    have h₂ : noise ρ f (exchange i j x) < noise ρ (sort i j f) x := by
      have hg : sort i j (fun y => f (exchange i j y)) ≠ fun y => f (exchange i j y) := by
        rw [sort_exchange]
        exact hr
      rw [← noise_exchange, ← sort_exchange i j f]
      exact gain_strict hg (weight ρ x) hw
    exact Compression.sqrt_strict (hb x).1 (hb _).1 (ha x).1 (ha _).1
      (noise_pair ρ i j f x) h₁ h₂
  have hp' (x : Cube n) : a x + a (exchange i j x) ≤ b x + b (exchange i j x) := by
    by_cases he : x i = x j
    · have h := noise_pair ρ i j f x
      rw [fixed x he] at h
      have h' : noise ρ (sort i j f) x = noise ρ f x := by linarith only [h]
      simp only [a,b,fixed x he,h',le_refl]
    cases hi : x i <;> cases hj : x j <;> simp [hi,hj] at he
    · exact (hp x hi hj).le
    · have h := hp (exchange i j x) (by simp [hj]) (by simp [hi])
      rw [exchange_twice] at h
      linarith only [h]
  let z : Cube n := fun k => if k = j then true else false
  have hstrict := hp z (by simp [z,hij.ne]) (by simp [z])
  have havg : avg (fun x => a x + a (exchange i j x)) <
      avg (fun x => b x + b (exchange i j x)) :=
    div_lt_div_of_pos_right
      (Finset.sum_lt_sum (fun x _ => hp' x) ⟨z,Finset.mem_univ _,hstrict⟩) (card_pos n)
  rw [avg_pair, avg_pair] at havg
  change avg a < avg b
  linarith only [havg]

theorem compress_pair (hρ : 0 < ρ) (hρ' : ρ < 1) (hij : i < j) (hf : Boolean f) :
    half ρ (sort i j f) ≤ half ρ f ∧
      (half ρ (sort i j f) = half ρ f → Dictator (sort i j f) → Dictator f) := by
  by_cases hs : sort i j f = f
  · rw [hs]
    exact ⟨le_rfl, fun _ h => h⟩
  by_cases hr : sort i j f = fun y => f (exchange i j y)
  · rw [hr, half_exchange]
    refine ⟨le_rfl, ?_⟩
    rintro _ ⟨k,b,hk⟩
    refine ⟨Equiv.swap i j k,b,?_⟩
    intro y
    simpa only [exchange_twice] using hk (exchange i j y)
  have h := strict hρ hρ' hij hf hs hr
  exact ⟨h.le, fun he => False.elim (h.ne he)⟩

def rank (y : Cube n) : ℝ := ∑ k, if y k then (k.val : ℝ) else 0

theorem rank_strict (hij : i < j) (y : Cube n) (hi : y i = false) (hj : y j = true) :
    rank (exchange i j y) < rank y := by
  let D := fun k : Fin n =>
    (if y k then (k.val : ℝ) else 0) - (if exchange i j y k then (k.val : ℝ) else 0)
  have hd : ∑ k ∈ ({i,j} : Finset (Fin n)), D k = ∑ k, D k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp only [D, exchange, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2, sub_self]
  apply sub_pos.mp
  unfold rank
  rw [← Finset.sum_sub_distrib]
  change 0 < ∑ k, D k
  rw [← hd]
  simpa [D, hi, hj, hij.ne] using hij

def potential (f : Cube n → ℝ) : ℝ := ∑ y, rank y * f y

private def Family (ρ : ℝ) (f g : Cube n → ℝ) : Prop :=
  Boolean g ∧ Balanced g ∧ Monotone g ∧ half ρ g ≤ half ρ f ∧
    (half ρ g = half ρ f → Dictator g → Dictator f)

private theorem family_sort (hρ : 0 < ρ) (hρ' : ρ < 1) (hij : i < j)
    {g : Cube n → ℝ} (hg : Family ρ f g) : Family ρ f (sort i j g) := by
  obtain ⟨hg,hb,hm,hle,he⟩ := hg
  obtain ⟨hh,hlift⟩ := compress_pair hρ hρ' hij hg
  refine ⟨boolean i j hg, ?_, monotone i j hm, hh.trans hle, ?_⟩
  · unfold Balanced
    rw [avg_sort]
    exact hb
  intro heq hd
  exact he (by linarith only [heq,hh,hle]) (hlift (by linarith only [heq,hh,hle]) hd)

/-- Select a maximum of the potential over the finite family of admissible
Boolean compressions. Every possible shift is then already sorted. -/
theorem compress_shifted (hρ : 0 < ρ) (hρ' : ρ < 1) (hf : Boolean f) (hb : Balanced f) :
    ∃ g : Cube n → ℝ, Boolean g ∧ Balanced g ∧ Monotone g ∧ Shifted g ∧
      half ρ g ≤ half ρ f ∧ (half ρ g = half ρ f → Dictator g → Dictator f) := by
  classical
  let all := (Finset.univ : Finset (Cube n → Bool)).image
    (fun w => fun y => if w y then (1 : ℝ) else 0)
  let A := all.filter (Family ρ f)
  have hmem (g : Cube n → ℝ) : g ∈ A ↔ Family ρ f g := by
    rw [show A = all.filter (Family ρ f) from rfl, Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
    refine Finset.mem_image.mpr ⟨fun y => decide (g y = 1), Finset.mem_univ _, ?_⟩
    funext y
    rcases h.1 y with hy | hy <;> simp [hy]
  obtain ⟨g,hg,hgb,hgm,hgf,hlift⟩ := NoiseStability.compress hρ hρ' hf hb
  have hn : A.Nonempty := ⟨g,(hmem g).mpr ⟨hg,hgb,hgm,hgf,hlift⟩⟩
  obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image A potential hn
  have hc := (hmem u).mp hu
  refine ⟨u,hc.1,hc.2.1,hc.2.2.1,?_,hc.2.2.2⟩
  intro i j hij y hi hj
  have he : sort i j u = u := by
    by_contra hs
    have hp : potential u < potential (sort i j u) :=
      gain_strict hs rank (rank_strict hij)
    exact (not_le_of_gt hp) (hmax _ ((hmem _).mpr (family_sort hρ hρ' hij hc)))
  have hy : sort i j u y ≤ u (exchange i j y) := by
    simp only [sort, hj, Bool.false_eq_true, ↓reduceIte]
    exact min_le_right _ _
  rw [he] at hy
  exact hy

end Shift

theorem shift_section {f : Cube (n+1) → ℝ} (hs : Shifted f) (b : Bool) :
    Shifted (fun y => f (prepend b y)) := by
  intro i j hij y hi hj
  have he : exchange i.succ j.succ (prepend b y) = prepend b (exchange i j y) := by
    funext k
    refine Fin.cases ?_ (fun l => ?_) k
    · simp [exchange, Equiv.swap_apply_def, Ne.symm (Fin.succ_ne_zero i),
        Ne.symm (Fin.succ_ne_zero j)]
    · simp only [exchange, Equiv.swap_apply_def, (Fin.succ_injective n).eq_iff,
        Second.prepend_succ]
      split_ifs <;> simp
  dsimp only
  rw [← he]
  exact hs i.succ j.succ (by simpa using hij) (prepend b y) (by simp [hi]) (by simp [hj])

private theorem mono_section {f : Cube (n+1) → ℝ} (hm : Monotone f) (b : Bool) :
    Monotone (fun y => f (prepend b y)) := by
  intro x y h
  apply hm
  intro k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp
  · simpa only [Second.prepend_succ] using h i

theorem sections_ordered {f : Cube (n+1) → ℝ} (hm : Monotone f) :
    ∀ y, lower f y ≤ upper f y := by
  intro y
  apply hm
  intro k
  refine Fin.cases ?_ (fun i => ?_) k <;> simp

theorem width_eq (f : Cube (n+1) → ℝ) :
    width f = avg (fun y => f y * sign (y 0)) := by
  have hc (b : Bool) : avg (fun y => f (prepend b y) * sign (prepend b y 0)) =
      sign b * avg (fun y => f (prepend b y)) := by
    rw [← avg_mul]
    apply congrArg avg
    funext y
    rw [Second.prepend_zero, mul_comm]
  rw [Second.avg_split (fun y => f y * sign (y 0)), hc, hc]
  unfold width lower upper
  simp only [sign, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Pair the two possible orientations of every transposition. -/
theorem least_of_shifted {f : Cube (n+1) → ℝ} (hs : Shifted f) : Least f := by
  intro j
  rw [width_eq]
  rcases (Fin.zero_le j).eq_or_lt with hj | hj
  · rw [← hj]
  let D := fun y => f y * sign (y j) - f y * sign (y 0)
  have hp (y : Cube (n+1)) : 0 ≤ D y + D (exchange 0 j y) := by
    dsimp only [D]
    rw [exchange_left, exchange_right]
    cases hy : y 0 <;> cases hy' : y j
    · simp
    · have he := hs 0 j hj (exchange 0 j y) (by simp [hy']) (by simp [hy])
      rw [exchange_twice] at he
      norm_num [sign]
      linarith only [he]
    · have he := hs 0 j hj y hy hy'
      norm_num [sign]
      linarith only [he]
    · simp
  have h := avg_mono (f := fun _ => 0) (g := fun y => D y + D (exchange 0 j y)) hp
  rw [avg_const, avg_add, avg_exchange] at h
  have h' : 0 ≤ avg D := by linarith only [h]
  apply sub_nonneg.mp
  rw [← avg_sub]
  exact h'

private theorem active_or_dummy {f : Cube (n+1) → ℝ} (h : ∀ y, lower f y ≤ upper f y) :
    upper f = lower f ∨ 0 < width f := by
  by_cases he : upper f = lower f
  · exact .inl he
  have hx : ∃ x, upper f x ≠ lower f x := by
    by_contra! ha
    exact he (funext ha)
  obtain ⟨x,hx⟩ := hx
  have hav : avg (lower f) < avg (upper f) :=
    div_lt_div_of_pos_right
      (Finset.sum_lt_sum (fun y _ => h y)
        ⟨x, Finset.mem_univ _, lt_of_le_of_ne (h x) (Ne.symm hx)⟩) (card_pos n)
  exact .inr (div_pos (sub_pos.mpr hav) (by norm_num : (0:ℝ) < 2))

/-! ## The seven-sign bound (67)

The proof computes the distribution of the sum of the seven signs by
recursion, retaining all other coordinates as parameters. -/

def signSum (n : ℕ) : (k : ℕ) → Cube (n+k) → ℝ
  | 0, _ => 0
  | k+1, y => sign (y 0) + signSum n k (fun i => y i.succ)

def walk (φ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, a => φ a
  | k+1, a => (walk φ k (a + sign false) + walk φ k (a + sign true)) / 2

private theorem walk_law (n k : ℕ) (φ : ℝ → ℝ) (a : ℝ) :
    avg (fun y => φ (a + signSum n k y)) = walk φ k a := by
  induction k generalizing a with
  | zero => simp only [signSum, add_zero, avg_const, walk]
  | succ k ih =>
    have hs (b : Bool) (y : Cube (n+k)) :
        φ (a + signSum n (k+1) (prepend b y)) = φ (a + sign b + signSum n k y) := by
      simp only [signSum, Second.prepend_zero, Second.prepend_succ, add_assoc]
    rw [Second.avg_split, walk]
    simp only [hs]
    rw [← ih (a + sign false), ← ih (a + sign true)]
    rfl

private def law7 (φ : ℝ → ℝ) : ℝ :=
  (φ (-7) + 7 * φ (-5) + 21 * φ (-3) + 35 * φ (-1) +
    35 * φ 1 + 21 * φ 3 + 7 * φ 5 + φ 7) / 128

set_option maxHeartbeats 800000 in
private theorem walk7 (φ : ℝ → ℝ) : walk φ 7 0 = law7 φ := by
  norm_num [walk, sign, law7]; ring

private theorem avg_seven (n : ℕ) (φ : ℝ → ℝ) :
    avg (fun y => φ (signSum n 7 y)) = law7 φ := by
  have h := walk_law n 7 φ 0
  rw [walk7] at h
  simpa only [zero_add] using h

theorem aggregate (N n k : ℕ) (f : Cube N → ℝ) (x : ℝ)
    (π : Cube N → Cube (n+k))
    (h : ∀ i, x ≤ avg (fun y => f y * sign (π y i))) :
    (k : ℝ) * x ≤ avg (fun y => f y * signSum n k (π y)) := by
  induction k with
  | zero => simp [signSum, avg_const]
  | succ k ih =>
    have h' := ih (fun y i => π y i.succ) (fun i => h i.succ)
    simp only [signSum, mul_add, avg_add, Nat.cast_succ]
    linarith only [h 0, h']

private def tail7 (t : ℝ) := law7 (fun w => max (w-t) 0)

private theorem tail7_neg (t : ℝ) : law7 (fun w => max (-w-t) 0) = tail7 t := by
  unfold tail7 law7
  simp only [neg_neg]
  ring

private theorem majorize (n : ℕ) (f : Cube (n+7) → ℝ) (hf : Boolean f) (t : ℝ) :
    avg (fun y => f y * signSum n 7 y) ≤ t * min (avg f) (1-avg f) + tail7 t := by
  rcases le_total (avg f) (1-avg f) with h | h
  · rw [min_eq_left h]
    have ht : avg (fun y => max (signSum n 7 y - t) 0) = tail7 t :=
      avg_seven n (fun w => max (w-t) 0)
    rw [← ht, ← avg_mul, ← avg_add]
    apply avg_mono
    intro y
    rcases hf y with h0 | h1
    · rw [h0]
      linarith only [le_max_right (signSum n 7 y - t) 0]
    · rw [h1]
      linarith only [le_max_left (signSum n 7 y - t) 0]
  · rw [min_eq_right h]
    have ht : avg (fun y => max (-signSum n 7 y - t) 0) = tail7 t :=
      (avg_seven n (fun w => max (-w-t) 0)).trans (tail7_neg t)
    have hw : avg (signSum n 7) = 0 := by
      have hh := avg_seven n (fun w => w)
      norm_num [law7] at hh
      exact hh
    calc
      _ ≤ avg (fun y => signSum n 7 y + t * (1 - f y) + max (-signSum n 7 y - t) 0) := by
        apply avg_mono
        intro y
        rcases hf y with h0 | h1
        · rw [h0]
          linarith only [le_max_left (-signSum n 7 y - t) 0]
        · rw [h1]
          linarith only [le_max_right (-signSum n 7 y - t) 0]
      _ = _ := by rw [avg_add, avg_add, avg_mul, avg_sub, avg_const, hw, ht, zero_add]

/-- At least seven coordinates and the least first-level coefficient imply (67). -/
theorem width_cap (f : Cube (n+1) → ℝ) (hn : 6 < n + 1) (hf : Boolean f)
    (hw : Least f) : width f ≤ cap7 (avg f) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 6 :=
    ⟨n-6, (Nat.sub_add_cancel (Nat.lt_succ_iff.mp hn)).symm⟩
  have ha : 7 * width f ≤ avg (fun y => f y * signSum r 7 y) := by
    simpa only [Nat.cast_ofNat] using aggregate (r+7) r 7 f (width f) (fun y => y) hw
  have h (t : ℝ) := ha.trans (majorize r f hf t)
  have h₇ := h 7
  have h₅ := h 5
  have h₃ := h 3
  have h₁ := h 1
  have t₇ : tail7 7 = 0 := by norm_num [tail7, law7, max_def]
  have t₅ : tail7 5 = 2/128 := by norm_num [tail7, law7, max_def]
  have t₃ : tail7 3 = 18/128 := by norm_num [tail7, law7, max_def]
  have t₁ : tail7 1 = 76/128 := by norm_num [tail7, law7, max_def]
  rw [t₇, add_zero] at h₇
  rw [t₅] at h₅
  rw [t₃] at h₃
  rw [t₁, one_mul] at h₁
  unfold cap7
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 7)).2
  rw [mul_comm]
  exact le_min h₇ (le_min h₅ (le_min h₃ h₁))

/-- Constant correction profiles and an affine target along this split. -/
def AffinePiece (P : Profiles) (m x : ℝ) : Prop :=
  P.B (m + x) + P.B (m - x) = 2 * P.B m ∧
  P.A₁ (m + x) = P.A₁ m ∧ P.A₁ (m - x) = P.A₁ m ∧
  P.A₂ (m + x) = P.A₂ m ∧ P.A₂ (m - x) = P.A₂ m

/-- The two families and their exact pole parameters. -/
def Regime (ρ : ℝ) (P : Profiles) (small : Bool) : Prop :=
  if small then
    1/400 ≤ s ρ ∧ s ρ ≤ 7/100 ∧ P.k₁ = 50/100 ∧ P.k₂ = 94/100
  else
    7/100 ≤ s ρ ∧ s ρ ≤ 13/40 ∧ P.k₁ = 30/100 ∧ P.k₂ = 85/100

/-- The local inputs to the induction. The extra eligibility condition is a
parameter so that the second family can exclude the two-bit OR neighborhood.
The structural field concerns only this condition and the three radial bounds. -/
structure Certificate (ρ : ℝ) where
  P : Profiles
  small : Bool
  regime : Regime ρ P small
  Eligible : {n : ℕ} → (Cube n → ℝ) → Prop
  compress : ∀ {n : ℕ} (f : Cube n → ℝ), Boolean f → Balanced f →
    ∃ g : Cube n → ℝ, Boolean g ∧ Balanced g ∧ Monotone g ∧ Shifted g ∧ Eligible g ∧
      half ρ g ≤ half ρ f ∧ (half ρ g = half ρ f → Dictator g → Dictator f)
  center₁ : P.A₁ (1/2) = 0
  center₂ : P.A₂ (1/2) = 0
  surplus : 0 < delta ρ P
  affine : ∀ m x : ℝ, 0 < x → x ≤ cap7 m →
    (m < 1/400 ∨ 399/400 < m) → AffinePiece P m x
  concave : ∀ m a b t : ℝ, 0 ≤ m → m ≤ 1 → 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
    0 ≤ t → t ≤ 1 →
    (1-t) * value ρ P m a + t * value ρ P m b ≤ value ρ P m ((1-t)*a + t*b)
  base : ∀ {n : ℕ} (f : Cube n → ℝ), n ≤ 6 → Boolean f → Monotone f → Shifted f →
    Eligible f → ¬Dictator f → s ρ * P.B (avg f) ≤ payment ρ P f
  children : ∀ {n : ℕ} (f : Cube (n+1) → ℝ), 6 < n+1 → Boolean f → Monotone f →
    Shifted f → Eligible f → ¬Dictator f → payment ρ P f ≤ s ρ * P.B (avg f) →
    Eligible (upper f) ∧ Eligible (lower f) ∧ Extra small (avg f) (width f)
  feasible : ∀ m x : ℝ, 1/400 ≤ m → m ≤ 399/400 → 0 < x → Guard small m x →
    ∃ K Q : ℝ, 0 < K ∧ 2 * s ρ * x * |Q| ≤ 1 - K * x ^ 2 ∧
      Split.WholeSquare (state ρ m x K Q) P

theorem poles (C : Certificate ρ) : Split.Admissible C.P.k₁ ∧ Split.Admissible C.P.k₂ := by
  have h := C.regime
  unfold Regime at h
  split at h <;> obtain ⟨_, _, h₁, h₂⟩ := h <;> rw [h₁, h₂] <;> norm_num [Split.Admissible]

theorem param_facts (hρ : 0 < ρ) (hρ' : ρ < 1) :
    0 < s ρ ∧ 0 ≤ flip ρ ∧ flip ρ ≤ 1 ∧ s ρ ^ 2 = 4 * flip ρ * (1 - flip ρ) := by
  have hr : 0 < 1 - ρ ^ 2 := by nlinarith
  unfold s flip
  refine ⟨Real.sqrt_pos.mpr hr, by linarith, by linarith, ?_⟩
  rw [Real.sq_sqrt hr.le]
  ring

theorem section_means (f : Cube (n+1) → ℝ) :
    avg (upper f) = avg f + width f ∧ avg (lower f) = avg f - width f := by
  have he : avg f = (avg (lower f) + avg (upper f)) / 2 := Second.avg_split f
  unfold width
  constructor <;> linarith only [he]

private theorem section_boolean {f : Cube (n+1) → ℝ} (hf : Boolean f) :
    Boolean (upper f) ∧ Boolean (lower f) :=
  ⟨fun y => hf (prepend true y), fun y => hf (prepend false y)⟩

private theorem boolean_avg {f : Cube n → ℝ} (hf : Boolean f) :
    0 ≤ avg f ∧ avg f ≤ 1 := by
  have h₁ := avg_mono (f := fun _ => 0) (g := f) (fun i => (hf.mem i).1)
  have h₂ := avg_mono (f := f) (g := fun _ => 1) (fun i => (hf.mem i).2)
  rw [avg_const] at h₁ h₂
  exact ⟨h₁,h₂⟩

private theorem lift_dictator (f : Cube (n+1) → ℝ) (he : upper f = lower f)
    (h : Dictator (upper f)) : Dictator f := by
  obtain ⟨i,b,hi⟩ := h
  refine ⟨i.succ, b, ?_⟩
  intro v
  obtain ⟨⟨bit,y⟩, hv⟩ := (Second.glue n).surjective v
  rw [← hv]
  change f (prepend bit y) = if prepend bit y i.succ = b then 1 else 0
  rw [Second.prepend_succ]
  cases bit
  · exact (congrFun he y).symm.trans (hi y)
  · exact hi y

/-- Mixing on the distinguished coordinate before taking square roots. -/
theorem noise_upper (ρ : ℝ) (f : Cube (n+1) → ℝ) (y : Cube n) :
    noise ρ f (prepend true y) =
      (1 - flip ρ) * noise ρ (upper f) y + flip ρ * noise ρ (lower f) y := by
  unfold noise
  rw [Second.sum_split]
  simp only [Second.weight_prepend, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  simp [bitWeight, upper, lower, flip]; ring

theorem noise_lower (ρ : ℝ) (f : Cube (n+1) → ℝ) (y : Cube n) :
    noise ρ f (prepend false y) =
      (1 - flip ρ) * noise ρ (lower f) y + flip ρ * noise ρ (upper f) y := by
  unfold noise
  rw [Second.sum_split]
  simp only [Second.weight_prepend, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  simp [bitWeight, upper, lower, flip]; ring

private theorem average_halfsum (f g : Cube n → ℝ) :
    (avg f + avg g) / 2 = avg (fun y => (f y + g y) / 2) := by
  have he : (fun y => (f y + g y) / 2) = (fun y => (1 / 2 : ℝ) * (f y + g y)) := by
    funext y
    ring
  rw [he, avg_mul, avg_add]
  ring

theorem payment_split (ρ : ℝ) (P : Profiles) (f : Cube (n+1) → ℝ) :
    payment ρ P f = avg (fun y => (value ρ P (avg f) (noise ρ f (prepend true y)) +
      value ρ P (avg f) (noise ρ f (prepend false y))) / 2) := by
  unfold payment
  rw [Second.avg_split, add_comm, average_halfsum]

/-! ## The translated profile at the central mean -/

def mass (n : ℕ) (_ : Cube n) : ℝ := 1 / (Fintype.card (Cube n) : ℝ)

theorem unif (f : Cube n → ℝ) :
    Split.avg Finset.univ (mass n) f = avg f := by
  unfold Split.avg mass avg
  rw [← Finset.mul_sum]
  ring

def roots (ρ : ℝ) (f : Cube n → ℝ) (y : Cube n) : ℝ := Real.sqrt (noise ρ f y)

theorem roots_sq (hρ : 0 < ρ) (hρ' : ρ < 1) {f : Cube n → ℝ} (hf : Boolean f)
    (y : Cube n) : roots ρ f y ^ 2 = noise ρ f y :=
  Real.sq_sqrt (noise_mem (by linarith : -1 ≤ ρ) hρ'.le hf.mem y).1

theorem avg_roots_sq (hρ : 0 < ρ) (hρ' : ρ < 1) {f : Cube n → ℝ} (hf : Boolean f) :
    avg (fun y => roots ρ f y ^ 2) = avg f := by
  simp only [roots_sq hρ hρ' hf, avg_noise]

theorem centered (hρ : 0 < ρ) (hρ' : ρ < 1) (C : Certificate ρ)
    {f : Cube n → ℝ} (hf : Boolean f) (hb : Balanced f) :
    payment ρ C.P f - bound ρ C.P (avg f) = half ρ f - benchmark ρ := by
  have hbal : avg f = 1/2 := hb
  have hy : Split.avg Finset.univ (mass n) (fun y => roots ρ f y ^ 2) = 1/2 := by
    rw [unif, avg_roots_sq hρ hρ' hf, hbal]
  have H := Split.center_transfer (state ρ 0 0 0 0) C.P Finset.univ (mass n) (roots ρ f)
    (param_facts hρ hρ').1.le C.center₁ C.center₂ hy
  rw [unif, unif] at H
  unfold payment
  rw [hbal, benchmark_formula (by linarith : -1 ≤ ρ) hρ'.le]
  exact H

/-! ## Applying the pointwise certificate on the smaller cube -/

private theorem ordered_roots (hρ : 0 < ρ) (hρ' : ρ < 1) {f : Cube (n+1) → ℝ}
    (hf : Boolean f) (horder : ∀ y, lower f y ≤ upper f y) (y : Cube n) :
    0 ≤ roots ρ (lower f) y ∧ roots ρ (lower f) y ≤ roots ρ (upper f) y ∧
    roots ρ (upper f) y ≤ 1 := by
  have hneg : -1 ≤ ρ := by linarith
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt ?_, ?_⟩
  · exact Finset.sum_le_sum (fun z _ =>
      mul_le_mul_of_nonneg_left (horder z) (weight_nonneg hneg hρ'.le y z))
  · have hu := (noise_mem hneg hρ'.le (section_boolean hf).1.mem y).2
    exact (Real.sqrt_le_left zero_le_one).2 (by simpa only [one_pow] using hu)

private theorem parent_average (hρ : 0 < ρ) (hρ' : ρ < 1)
    (P : Profiles) {f : Cube (n+1) → ℝ} (hf : Boolean f) (K Q : ℝ) :
    Split.avg Finset.univ (mass n) (fun y =>
      Split.parent (state ρ (avg f) (width f) K Q) P (flip ρ)
        (roots ρ (upper f) y) (roots ρ (lower f) y)) = payment ρ P f := by
  obtain ⟨hu,hl⟩ := section_boolean hf
  rw [unif, payment_split]
  apply congrArg avg
  funext y
  unfold Split.parent Split.bar Split.mix
  rw [roots_sq hρ hρ' hu, roots_sq hρ hρ' hl, noise_upper, noise_lower]
  rfl

private theorem root_difference (hρ : 0 < ρ) (hρ' : ρ < 1)
    {f : Cube (n+1) → ℝ} (hf : Boolean f) :
    Split.avg Finset.univ (mass n)
      (fun y => roots ρ (upper f) y ^ 2 - roots ρ (lower f) y ^ 2) = 2 * width f := by
  obtain ⟨hu,hl⟩ := section_boolean hf
  rw [unif, avg_sub, avg_roots_sq hρ hρ' hu, avg_roots_sq hρ hρ' hl]
  unfold width
  ring

/-- A central split is strict even when both children are sharp. -/
theorem central_step (hρ : 0 < ρ) (hρ' : ρ < 1) (C : Certificate ρ)
    {f : Cube (n+1) → ℝ} (hf : Boolean f)
    (horder : ∀ y, lower f y ≤ upper f y)
    (hml : 1/400 ≤ avg f) (hmh : avg f ≤ 399/400)
    (hx : 0 < width f) (hg : Guard C.small (avg f) (width f))
    (hu : Good ρ C.P (upper f)) (hl : Good ρ C.P (lower f)) :
    bound ρ C.P (avg f) < payment ρ C.P f := by
  obtain ⟨K,Q,hK,hw,hsquare⟩ := C.feasible (avg f) (width f) hml hmh hx hg
  obtain ⟨hs,hp,hq,hsp⟩ := param_facts hρ hρ'
  obtain ⟨hk₁,hk₂⟩ := poles C
  obtain ⟨hmu,hml'⟩ := section_means f
  let d := state ρ (avg f) (width f) K Q
  have hparent := parent_average hρ hρ' C.P hf K Q
  rw [← hparent]
  refine Split.strict_split d C.P Finset.univ (mass n)
    (roots ρ (upper f)) (roots ρ (lower f)) (flip ρ) (delta ρ C.P)
    (fun _ _ => div_nonneg zero_le_one (card_pos n).le)
    (fun y _ => ordered_roots hρ hρ' hf horder y) hp hq hs hx hsp hK C.surplus hw
    hk₁ hk₂ hsquare (root_difference hρ hρ' hf) ?_ ?_
  · rw [unif]
    change bound ρ C.P (avg f + width f) ≤
      avg (fun y => value ρ C.P (avg f + width f) (noise ρ (upper f) y))
    rw [← hmu]
    exact hu.1
  · rw [unif]
    change bound ρ C.P (avg f - width f) ≤
      avg (fun y => value ρ C.P (avg f - width f) (noise ρ (lower f) y))
    rw [← hml']
    exact hl.1

/-! ## End intervals and dummy coordinates -/

private theorem child_values (P : Profiles) (f : Cube (n+1) → ℝ)
    (ha : AffinePiece P (avg f) (width f)) (ρ t : ℝ) :
    value ρ P (avg (upper f)) t = value ρ P (avg f) t ∧
    value ρ P (avg (lower f)) t = value ρ P (avg f) t := by
  obtain ⟨_, h₁, h₂, h₃, h₄⟩ := ha
  obtain ⟨hu,hl⟩ := section_means f
  unfold value Split.cost
  rw [hu,hl,h₁,h₂,h₃,h₄]
  exact ⟨rfl,rfl⟩

private theorem affine_payment (hρ : 0 < ρ) (hρ' : ρ < 1) (C : Certificate ρ)
    {f : Cube (n+1) → ℝ} (hf : Boolean f)
    (ha : AffinePiece C.P (avg f) (width f)) :
    (payment ρ C.P (upper f) + payment ρ C.P (lower f)) / 2 ≤ payment ρ C.P f := by
  obtain ⟨_,hp,hq,_⟩ := param_facts hρ hρ'
  obtain ⟨hu,hl⟩ := section_boolean hf
  obtain ⟨hm₀,hm₁⟩ := boolean_avg hf
  have hneg : -1 ≤ ρ := by linarith
  rw [payment_split ρ C.P f]
  unfold payment
  rw [average_halfsum]
  apply avg_mono
  intro y
  rw [(child_values C.P f ha ρ _).1, (child_values C.P f ha ρ _).2,
      noise_upper, noise_lower]
  obtain ⟨ha₀,ha₁⟩ := noise_mem hneg hρ'.le hu.mem y
  obtain ⟨hb₀,hb₁⟩ := noise_mem hneg hρ'.le hl.mem y
  have Hu := C.concave _ _ _ _ hm₀ hm₁ ha₀ ha₁ hb₀ hb₁ hp hq
  have Hl := C.concave _ _ _ _ hm₀ hm₁ hb₀ hb₁ ha₀ ha₁ hp hq
  linarith only [Hu, Hl]

/-- It suffices to use weak concavity. Equality forces *both* children to be
dictators. Their means coincide, leaving only a dummy split. -/
theorem affine_step (hρ : 0 < ρ) (hρ' : ρ < 1) (C : Certificate ρ)
    {f : Cube (n+1) → ℝ} (hf : Boolean f)
    (ha : AffinePiece C.P (avg f) (width f))
    (hactive : upper f = lower f ∨ 0 < width f)
    (hu : Good ρ C.P (upper f)) (hl : Good ρ C.P (lower f)) :
    Good ρ C.P f := by
  have hp := affine_payment hρ hρ' C hf ha
  have hb : bound ρ C.P (avg (upper f)) + bound ρ C.P (avg (lower f)) =
      2 * bound ρ C.P (avg f) := by
    obtain ⟨hmu,hml⟩ := section_means f
    rw [hmu,hml]
    unfold bound
    linarith only [congrArg (fun t : ℝ => s ρ * t) ha.1]
  constructor
  · linarith only [hp, hb, hu.1, hl.1]
  intro he
  have du := hu.2 (by linarith only [hp, hb, hu.1, hl.1, he])
  have dl := hl.2 (by linarith only [hp, hb, hu.1, hl.1, he])
  rcases hactive with hsame | hpos
  · exact lift_dictator f hsame du
  · have hue : avg (upper f) = 1/2 := du.balanced
    have hle : avg (lower f) = 1/2 := dl.balanced
    unfold width at hpos
    linarith only [hpos, hue, hle]

/-! ## Induction and equality -/

private theorem good_of_strict (P : Profiles) (f : Cube n → ℝ)
    (h : bound ρ P (avg f) < payment ρ P f) : Good ρ P f :=
  ⟨h.le, fun he => False.elim (h.ne he.symm)⟩

private theorem good_of_unshifted (hρ : 0 < ρ) (hρ' : ρ < 1) (C : Certificate ρ)
    {f : Cube n → ℝ} (h : s ρ * C.P.B (avg f) ≤ payment ρ C.P f) :
    Good ρ C.P f := by
  apply good_of_strict
  unfold bound
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (sub_lt_self _ C.surplus)
    (param_facts hρ hρ').1) h

private theorem good_base (hρ : 0 < ρ) (hρ' : ρ < 1) (C : Certificate ρ)
    (hn : n ≤ 6) {f : Cube n → ℝ} (hf : Boolean f)
    (hm : Monotone f) (hs : Shifted f) (hc : C.Eligible f) :
    Good ρ C.P f := by
  by_cases hd : Dictator f
  · have he := centered hρ hρ' C hf hd.balanced
    have hdict : half ρ f = benchmark ρ := score_dictator Real.sqrt ρ hd
    exact ⟨by linarith only [he,hdict], fun _ => hd⟩
  · exact good_of_unshifted hρ hρ' C (C.base f hn hf hm hs hc hd)

/-- Induction on the dimension, including inactive first coordinates. -/
theorem induction_bound (hρ : 0 < ρ) (hρ' : ρ < 1) (C : Certificate ρ)
    {f : Cube n → ℝ} (hf : Boolean f) (hm : Monotone f) (hs : Shifted f)
    (hc : C.Eligible f) : Good ρ C.P f := by
  induction n with
  | zero => exact good_base hρ hρ' C (Nat.zero_le 6) hf hm hs hc
  | succ n ih =>
    rcases le_or_gt (n+1) 6 with hbase | hlarge
    · exact good_base hρ hρ' C hbase hf hm hs hc
    by_cases hd : Dictator f
    · have he := centered hρ hρ' C hf hd.balanced
      have hdict : half ρ f = benchmark ρ := score_dictator Real.sqrt ρ hd
      exact ⟨by linarith only [he,hdict], fun _ => hd⟩
    rcases le_total (s ρ * C.P.B (avg f)) (payment ρ C.P f) with heasy | hhard
    · exact good_of_unshifted hρ hρ' C heasy
    obtain ⟨hcu,hcl,hextra⟩ := C.children f hlarge hf hm hs hc hd hhard
    obtain ⟨hbu,hbl⟩ := section_boolean hf
    have horder := sections_ordered hm
    have hu := ih hbu (mono_section hm true) (shift_section hs true) hcu
    have hl := ih hbl (mono_section hm false) (shift_section hs false) hcl
    rcases active_or_dummy horder with hdummy | hx
    · have hz : width f = 0 := by unfold width; rw [hdummy, sub_self, zero_div]
      have ha : AffinePiece C.P (avg f) (width f) := by
        simp [AffinePiece, hz, two_mul]
      exact affine_step hρ hρ' C hf ha (.inl hdummy) hu hl
    have hg : Guard C.small (avg f) (width f) :=
      ⟨width_cap f hlarge hf (least_of_shifted hs), hextra⟩
    rcases lt_or_ge (avg f) (1/400) with hlo | hlo
    · exact affine_step hρ hρ' C hf (C.affine _ _ hx hg.1 (.inl hlo)) (.inr hx) hu hl
    rcases lt_or_ge (399/400) (avg f) with hhi | hhi
    · exact affine_step hρ hρ' C hf (C.affine _ _ hx hg.1 (.inr hhi)) (.inr hx) hu hl
    exact good_of_strict _ _ (central_step hρ hρ' C hf horder hlo hhi hx hg hu hl)

/-- Section 11, Theorem 8, conditional on its local certificate. -/
theorem theorem8 (hρ : 0 < ρ) (hρ' : ρ < 1) (C : Certificate ρ)
    {n : ℕ} {f : Cube n → ℝ} (hf : Boolean f) (hb : Balanced f) :
    benchmark ρ ≤ half ρ f ∧ (half ρ f = benchmark ρ ↔ Dictator f) := by
  obtain ⟨g,hg,hgb,hm,hs,he,hgf,hlift⟩ := C.compress f hf hb
  have hc := centered hρ hρ' C hg hgb
  have hg' := induction_bound hρ hρ' C hg hm hs he
  have hlow : benchmark ρ ≤ half ρ g := by linarith only [hg'.1, hc]
  refine ⟨hlow.trans hgf, ?_, fun hd => score_dictator Real.sqrt ρ hd⟩
  intro h
  exact hlift (by linarith only [hlow,hgf,h]) (hg'.2 (by linarith only [hlow,hgf,h,hc]))

end NoiseStability.Bridge
end
end


/- Module Removal -/
section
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
end
end


/- Module Reverse -/
section
/-!
# Tensorization of reverse hypercontractivity for the square-root output

The input is the scalar two-point inequality.  For each of the two output
sections the weighted Euclidean triangle inequality permits replacing
square roots of noisy child values by their averages.  This step does not
require a bound on the dimension or on the input values.
-/

noncomputable section
namespace NoiseStability.Reverse

open Second

/-- Scalar assumption in the normalization of Section 3. -/
def TwoPoint (ρ : ℝ) : Prop :=
  ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
    ((a ^ (1-ρ^2/2 : ℝ) + b ^ (1-ρ^2/2 : ℝ))/2) ^ (1/(2*(1-ρ^2/2)) : ℝ) ≤
      (Real.sqrt (((1+ρ)/2)*a + ((1-ρ)/2)*b) +
        Real.sqrt (((1-ρ)/2)*a + ((1+ρ)/2)*b))/2

variable {n : ℕ}

theorem noise_first (ρ : ℝ) (f : Cube (n+1) → ℝ) (b : Bool) (x : Cube n) :
    noise ρ f (prepend b x) =
      bitWeight ρ b false * noise ρ (fun y => f (prepend false y)) x +
      bitWeight ρ b true * noise ρ (fun y => f (prepend true y)) x := by
  unfold noise
  rw [sum_split]
  simp only [weight_prepend, Finset.mul_sum, mul_assoc]

private lemma avg_nn (f : Cube n → ℝ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg fun x _ => hf x) (card_pos n).le

private theorem weighted_cauchy {u v a b p q : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p*a*Real.sqrt u + q*b*Real.sqrt v ≤
      Real.sqrt (p*a^2 + q*b^2) * Real.sqrt (p*u + q*v) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (p*a^2 + q*b^2) * (p*(Real.sqrt u)^2 + q*(Real.sqrt v)^2) := by
      linarith only [mul_nonneg (mul_nonneg hp hq)
        (sq_nonneg (a * Real.sqrt v - b * Real.sqrt u))]
    _ = _ := by rw [Real.sq_sqrt hu, Real.sq_sqrt hv]

/-- Weighted two-dimensional triangle inequality, written in squared coordinates. -/
theorem sqrt_average {X Y : Cube n → ℝ} {p q : ℝ}
    (hX : ∀ x, 0 ≤ X x) (hY : ∀ x, 0 ≤ Y x) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Real.sqrt (p*(avg fun x => Real.sqrt (X x))^2 + q*(avg fun x => Real.sqrt (Y x))^2)
      ≤ avg (fun x => Real.sqrt (p*X x + q*Y x)) := by
  let a := avg (fun x => Real.sqrt (X x))
  let b := avg (fun x => Real.sqrt (Y x))
  let r := Real.sqrt (p*a^2 + q*b^2)
  let Z := fun x => Real.sqrt (p*X x + q*Y x)
  have h (x : Cube n) : p*a*Real.sqrt (X x) + q*b*Real.sqrt (Y x) ≤ r*Z x :=
    weighted_cauchy (hX x) (hY x) hp hq
  have hs := avg_mono h
  rw [avg_add, avg_mul, avg_mul, avg_mul] at hs
  change p*a*a + q*b*b ≤ r * avg Z at hs
  change r ≤ avg Z
  rcases (Real.sqrt_nonneg (p*a^2 + q*b^2)).eq_or_lt with hr|hr
  · exact hr.symm.trans_le (avg_nn Z (fun x => Real.sqrt_nonneg _))
  · apply le_of_mul_le_mul_left _ hr
    have hsq : r^2 = p*a^2 + q*b^2 := Real.sq_sqrt (by positivity)
    change r*r ≤ r*avg Z
    linarith only [hs, hsq]

private theorem mix_lower {X Y : Cube n → ℝ} {a b p q : ℝ}
    (hX : ∀ x, 0 ≤ X x) (hY : ∀ x, 0 ≤ Y x)
    (hu : Real.sqrt a ≤ avg (fun x => Real.sqrt (X x)))
    (hv : Real.sqrt b ≤ avg (fun x => Real.sqrt (Y x)))
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Real.sqrt (p*a + q*b) ≤ avg (fun x => Real.sqrt (p*X x + q*Y x)) := by
  apply le_trans _ (sqrt_average hX hY hp hq)
  apply Real.sqrt_le_sqrt
  exact add_le_add (mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff.mp hu).2) hp)
    (mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff.mp hv).2) hq)

private theorem regroup {a β : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (a ^ (1/β : ℝ)) = a ^ (1/(2*β) : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha, div_mul_div_comm]
  ring_nf

private theorem tensor_general {ρ β : ℝ}
    (hρ : -1 ≤ ρ) (hr : ρ ≤ 1) (hβ : 0 < β)
    (h2 : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      ((a ^ β + b ^ β)/2) ^ (1/(2*β) : ℝ) ≤
        (Real.sqrt (((1+ρ)/2)*a + ((1-ρ)/2)*b) +
          Real.sqrt (((1-ρ)/2)*a + ((1+ρ)/2)*b))/2)
    {f : Cube n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (avg (fun x => f x ^ β)) ^ (1/(2*β) : ℝ) ≤ half ρ f := by
  induction n with
  | zero =>
    let a := f (fun _ => false)
    have ha : 0 ≤ a := hf _
    have he : ∀ x, f x = a := fun x => congrArg f (Subsingleton.elim _ _)
    have hne (x : Cube 0) : noise ρ f x = a := by
      unfold noise
      simp only [he, ← Finset.sum_mul, weight_sum, one_mul]
    unfold half score
    simp only [hne, he, avg_const, ← Real.rpow_mul ha]
    rw [show β * (1 / (2*β)) = 1/2 by field_simp; ring, Real.sqrt_eq_rpow]
  | succ k ih =>
    let F := fun x => f (prepend false x)
    let G := fun x => f (prepend true x)
    let A := avg (fun x => F x ^ β)
    let B := avg (fun x => G x ^ β)
    have hp : 0 ≤ (1-ρ)/2 := by linarith
    have hq : 0 ≤ (1+ρ)/2 := by linarith
    have hA : 0 ≤ A := avg_nn _ (fun x => Real.rpow_nonneg (hf _) _)
    have hB : 0 ≤ B := avg_nn _ (fun x => Real.rpow_nonneg (hf _) _)
    have hF : ∀ x, 0 ≤ noise ρ F x :=
      fun x => Finset.sum_nonneg fun y _ => mul_nonneg (weight_nonneg hρ hr x y) (hf _)
    have hG : ∀ x, 0 ≤ noise ρ G x :=
      fun x => Finset.sum_nonneg fun y _ => mul_nonneg (weight_nonneg hρ hr x y) (hf _)
    have hu : Real.sqrt (A^(1/β : ℝ)) ≤ avg (fun x => Real.sqrt (noise ρ F x)) := by
      rw [regroup hA]
      exact ih (f := F) (fun x => hf _)
    have hv : Real.sqrt (B^(1/β : ℝ)) ≤ avg (fun x => Real.sqrt (noise ρ G x)) := by
      rw [regroup hB]
      exact ih (f := G) (fun x => hf _)
    have ha := Real.rpow_nonneg hA (1/β)
    have hb := Real.rpow_nonneg hB (1/β)
    have hc := h2 ha hb
    rw [← Real.rpow_mul hA, ← Real.rpow_mul hB, show (1/β)*β = 1 by field_simp,
      Real.rpow_one, Real.rpow_one] at hc
    unfold half score
    rw [avg_split, avg_split (fun x => Real.sqrt (noise ρ f x))]
    apply le_trans hc
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simp only [noise_first]
    exact add_le_add (mix_lower hF hG hu hv hq hp) (mix_lower hF hG hu hv hp hq)

/-- Reverse hypercontractivity in the parameter range of the low-correlation theorem. -/
theorem tensor {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1/2) (h2 : TwoPoint ρ)
    {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (avg (fun x => f x ^ (1-ρ^2/2 : ℝ))) ^ (1/(2*(1-ρ^2/2)) : ℝ) ≤ half ρ f :=
  tensor_general (ρ := ρ) (β := 1 - ρ^2/2) (by linarith) (by linarith)
    (by nlinarith) h2 hf

end NoiseStability.Reverse
end
end


/- Module Transfer -/
section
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
end
end


/- Module Curvature -/
section
/-!
# Real soundness of the Section 11 control certificates

This file proves the curvature-factor inequality of mark 18 for every
nonnegative partition of unity on the controls. In particular, this is
uniform in the weights used to evaluate any one cubic B-spline, the
interpolation parameter of the tables, and the real argument of Q.
The knot check is also interpreted over the reals for the central margin.

The proof is independent of the supplementary mesh replay. The constants
are the declared rational bounds, including the 6 digits after the point.
-/

noncomputable section
namespace NoiseStability.Certificates
open scoped BigOperators

set_option maxHeartbeats 2000000

/-- A cubic in homogeneous coordinates, starting with the coefficient of v³. -/
def Cubic.value (p : Cubic) (u v : ℝ) : ℝ :=
  (p.c₀ : ℝ)*v^3 + (p.c₁ : ℝ)*u*v^2 + (p.c₂ : ℝ)*u^2*v + (p.c₃ : ℝ)*u^3

def Sextic.value (p : Sextic) (u v : ℝ) : ℝ :=
  (p.c₀ : ℝ)*v^6 + (p.c₁ : ℝ)*u*v^5 + (p.c₂ : ℝ)*u^2*v^4 +
  (p.c₃ : ℝ)*u^3*v^3 + (p.c₄ : ℝ)*u^4*v^2 + (p.c₅ : ℝ)*u^5*v + (p.c₆ : ℝ)*u^6

theorem product_value (x y : Cubic) (u v : ℝ) :
    (product x y).value u v = x.value u v * y.value u v := by
  unfold Sextic.value product Cubic.value
  push_cast
  ring

theorem combine_value (A B C : Int) (x y z : Sextic) (u v : ℝ) :
    (combine A B C x y z).value u v =
      (A:ℝ) * x.value u v + (B:ℝ) * y.value u v + (C:ℝ) * z.value u v := by
  unfold Sextic.value combine
  push_cast
  ring

theorem left_value (p : Sextic) (u v : ℝ) :
    (leftHalf p).value u v = p.value u (u+2*v) := by
  unfold Sextic.value leftHalf
  push_cast
  ring

theorem swap_value (p : Sextic) (u v : ℝ) :
    (swap p).value u v = p.value v u := by
  unfold Sextic.value swap
  ring

theorem right_value (p : Sextic) (u v : ℝ) :
    (rightHalf p).value u v = p.value (2*u+v) v := by
  rw [rightHalf, swap_value, left_value, swap_value, add_comm v (2*u)]

theorem coeff_nonneg (p : Sextic) (hp : p.ok = true) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ p.value u v := by
  simp only [Sextic.ok, Bool.and_eq_true, decide_eq_true_eq] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩
  unfold Sextic.value
  positivity

/-- Both subintervals are needed. The equality case u = v is covered too. -/
theorem covers_sound (n : Nat) (p : Sextic) (hp : covers n p = true)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ p.value u v := by
  induction n generalizing p u v with
  | zero => exact coeff_nonneg p hp hu hv
  | succ n ih =>
    simp only [covers, Bool.or_eq_true, Bool.and_eq_true] at hp
    rcases hp with hp | ⟨hl,hr⟩
    · exact coeff_nonneg p hp hu hv
    rcases le_total u v with huv | hvu
    · have h := ih _ hl u ((v-u)/2) hu (by linarith)
      rw [left_value, show u + 2 * ((v-u)/2) = v by ring] at h
      exact h
    · have h := ih _ hr ((u-v)/2) v (by linarith) hv
      rw [right_value, show 2 * ((u-v)/2) + v = u by ring] at h
      exact h

/-- The output of the normalized second derivative calculation in §11. -/
def Q (k y : ℝ) : ℝ := (1-k)*y^2*(3-k*y)/(1-k*y)^3

theorem denom_value (K : Int) (y : ℝ) :
    (denom K).value y (1-y) = 1000000 * (1 - (K:ℝ)/100*y)^3 := by
  unfold Cubic.value denom
  push_cast
  ring

theorem numer_value (K : Int) (y : ℝ) :
    (numer K).value y (1-y) =
      1000000 * (1-(K:ℝ)/100)*y^2*(3-(K:ℝ)/100*y) := by
  unfold Cubic.value numer
  push_cast
  ring

theorem q_relation {K : Int} (h₁ : 0 < K) (h₂ : K < 100)
    {y : ℝ} (hy : y ≤ 1) :
    0 < (denom K).value y (1-y) ∧
    (numer K).value y (1-y) = (denom K).value y (1-y) * Q ((K:ℝ)/100) y := by
  have hK : (0:ℝ) < K := by exact_mod_cast h₁
  have hK' : (K:ℝ) < 100 := by exact_mod_cast h₂
  have hp : 0 < 1 - (K:ℝ)/100*y := by
    linarith [mul_le_mul_of_nonneg_left hy hK.le]
  rw [denom_value, numer_value]
  constructor
  · positivity
  · unfold Q
    generalize (K:ℝ) / 100 = k at hp ⊢
    field_simp [hp.ne']
    ring

/-- The accepted integer polynomial controls the real curvature factor,
after multiplying by the shared positive scale 2*d*10^11. -/
theorem control_sound {d K H bound a b : Int} (hK : 0 < K) (hKH : K < H)
    (hH : H < 100) (hc : controlOK d K H bound a b = true)
    {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    2 * (d:ℝ) * (unitScale:ℝ) * ((bound:ℝ)/1000000) ≤
      2 * (d:ℝ) * (unitScale:ℝ) +
      (a:ℝ)*Q ((K:ℝ)/100) y + (b:ℝ)*Q ((H:ℝ)/100) y := by
  obtain ⟨hk,ek⟩ := q_relation hK (hKH.trans hH) hy'
  obtain ⟨hh,eh⟩ := q_relation (hK.trans hKH) hH hy'
  unfold controlOK at hc
  have hw := covers_sound _ _ hc y (1-y) hy (sub_nonneg.mpr hy')
  rw [combine_value, product_value, product_value, product_value, ek, eh] at hw
  push_cast at hw
  let C := 1000000 * (denom K).value y (1-y) * (denom H).value y (1-y)
  have hC : 0 < C := by unfold C; positivity
  apply le_of_mul_le_mul_left _ hC
  apply sub_nonneg.mp
  unfold C
  convert hw using 1
  ring

def lerp (x y t : ℝ) : ℝ := (1-t)*x + t*y

def parameter (s t : Table) (d : Int) (w : ℝ) : ℝ :=
  lerp s.label t.label w / (d:ℝ)

def entry (a : Row → Int) (r : Row × Row) (w : ℝ) : ℝ :=
  lerp (a r.1) (a r.2) w / (unitScale:ℝ)

/-- Convert the three integer Bernstein inequalities to the pointwise
quadratic inequality for every real interpolation parameter. -/
theorem row_sound {d K H bound : Int} (hd : 0 < d) (hK : 0 < K)
    (hKH : K < H) (hH : H < 100) {s t : Table} {r : Row × Row}
    (hc : rowOK (controlOK d K H bound) s.label t.label r.1 r.2 = true)
    {w y : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (bound:ℝ)/1000000 ≤ 1 + parameter s t d w *
      (entry Row.a₁ r w * Q ((K:ℝ)/100) y + entry Row.a₂ r w * Q ((H:ℝ)/100) y) := by
  simp only [rowOK, Bool.and_eq_true] at hc
  rcases hc with ⟨⟨l,m⟩,r'⟩
  have left := control_sound hK hKH hH l hy hy'
  have mid := control_sound hK hKH hH m hy hy'
  have right := control_sound hK hKH hH r' hy hy'
  push_cast at left mid right
  have hc₀ := mul_le_mul_of_nonneg_left left (sq_nonneg (1-w))
  have hc₁ := mul_le_mul_of_nonneg_left mid
    (show (0:ℝ) ≤ 2*w*(1-w) from mul_nonneg (by positivity) (sub_nonneg.mpr hw'))
  have hc₂ := mul_le_mul_of_nonneg_left right (sq_nonneg w)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hu : (0:ℝ) < unitScale := by norm_num [unitScale]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 * (d:ℝ) * (unitScale:ℝ) by positivity)
  unfold parameter entry lerp
  convert add_le_add (add_le_add hc₀ hc₁) hc₂ using 1
  · ring
  · field_simp [hd'.ne',hu.ne']
    ring

/-- The two profiles may use any common nonnegative weights of sum one.
The spline basis at a fixed mean is one such choice. -/
def weighted {ι : Type*} [Fintype ι] (c : ι → Row × Row) (ω : ι → ℝ)
    (a : Row → Int) (w : ℝ) : ℝ := ∑ i, ω i * entry a (c i) w

theorem family_sound {d K H bound : Int} {tables : List Table}
    (hf : familyOK tables d K H bound = true)
    {s t : Table} (hst : (s,t) ∈ tables.zip tables.tail)
    {ι : Type*} [Fintype ι] (c : ι → Row × Row) (ω : ι → ℝ)
    (hc : ∀ i, c i ∈ s.rows.zip t.rows) (hω : ∀ i, 0 ≤ ω i) (hω' : ∑ i, ω i = 1)
    {w y : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (bound:ℝ)/1000000 ≤ 1 + parameter s t d w *
      (weighted c ω Row.a₁ w * Q ((K:ℝ)/100) y + weighted c ω Row.a₂ w * Q ((H:ℝ)/100) y) := by
  simp only [familyOK, Bool.and_eq_true, decide_eq_true_eq] at hf
  rcases hf with ⟨⟨⟨⟨hd,hK⟩,hKH⟩,hH⟩,hall⟩
  have hs : spanOK (controlOK d K H bound) s t = true := List.all_eq_true.mp hall _ hst
  simp only [spanOK, Bool.and_eq_true] at hs
  have hrow (i : ι) : rowOK (controlOK d K H bound) s.label t.label
      (c i).1 (c i).2 = true := List.all_eq_true.mp hs.2 _ (hc i)
  calc
    (bound:ℝ)/1000000 = ∑ i, ω i * ((bound:ℝ)/1000000) := by
      rw [← Finset.sum_mul, hω', one_mul]
    _ ≤ ∑ i, ω i * (1 + parameter s t d w *
          (entry Row.a₁ (c i) w * Q ((K:ℝ)/100) y +
           entry Row.a₂ (c i) w * Q ((H:ℝ)/100) y)) := by
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (row_sound (s := s) (t := t) (r := c i) hd hK hKH hH (hrow i) hw hw' hy hy') (hω i))
    _ = (∑ i, ω i) + parameter s t d w *
          (weighted c ω Row.a₁ w * Q ((K:ℝ)/100) y +
           weighted c ω Row.a₂ w * Q ((H:ℝ)/100) y) := by
      unfold weighted
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hω']

theorem k_curvature {s t : Table} (hst : (s,t) ∈ kTables.zip kTables.tail)
    {ι : Type*} [Fintype ι] (c : ι → Row × Row) (ω : ι → ℝ)
    (hc : ∀ i, c i ∈ s.rows.zip t.rows) (hω : ∀ i, 0 ≤ ω i) (hω' : ∑ i, ω i = 1)
    {w y : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (108316:ℝ)/1000000 ≤ 1 + parameter s t 1000 w *
      (weighted c ω Row.a₁ w * Q (30/100) y + weighted c ω Row.a₂ w * Q (85/100) y) := by
  simpa only [Int.cast_ofNat] using family_sound k_coefficients hst c ω hc hω hω' hw hw' hy hy'

theorem g_curvature {s t : Table} (hst : (s,t) ∈ gTables.zip gTables.tail)
    {ι : Type*} [Fintype ι] (c : ι → Row × Row) (ω : ι → ℝ)
    (hc : ∀ i, c i ∈ s.rows.zip t.rows) (hω : ∀ i, 0 ≤ ω i) (hω' : ∑ i, ω i = 1)
    {w y : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (113888:ℝ)/1000000 ≤ 1 + parameter s t 100000 w *
      (weighted c ω Row.a₁ w * Q (50/100) y + weighted c ω Row.a₂ w * Q (94/100) y) := by
  simpa only [Int.cast_ofNat] using family_sound g_coefficients hst c ω hc hω hω' hw hw' hy hy'

/-! ### The strict central margin -/

theorem center_margin {N J m d : ℝ} (hp : 0 < N) (hj : 0 < J)
    (hm : 0 < m) (hd : 0 < d)
    (h : d*J*J < 4*m*N*N + 4*d*N*J) :
    1 / (2*(1+Real.sqrt (1+m/d))) < N/J := by
  let B := N/J
  let r := Real.sqrt (1+m/d)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = 1+m/d := Real.sq_sqrt (by positivity)
  have hb : 0 < B := div_pos hp hj
  have ht : 1 < 4*(m/d)*B^2 + 4*B := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ d*J*J by positivity)
    rw [mul_one]
    refine lt_of_lt_of_eq h ?_
    unfold B
    field_simp [hd.ne',hj.ne']
    ring
  change 1 / (2*(1+r)) < B
  rw [div_lt_iff₀ (by positivity : 0 < 2*(1+r))]
  by_contra! hc
  have ha : 0 ≤ 1 - 2*B - 2*r*B := by linarith
  have hplus : 0 ≤ 1 - 2*B + 2*r*B := by linarith [mul_nonneg hr hb.le]
  have hprod := mul_nonneg ha hplus
  rw [show (1 - 2*B - 2*r*B) * (1 - 2*B + 2*r*B) =
        1 - 4*B + 4*B^2 - 4*r^2*B^2 by ring, hr2] at hprod
  linarith only [hprod,ht]

/-- Interpretation of the central three controls in every accepted table. -/
theorem knot_center {ts : List Table} {labels : List Int} {d : Int}
    (hk : knotsOK ts labels d = true) {t : Table} (ht : t ∈ ts) :
    ∃ x y z rest, t.rows.drop 14 = x :: y :: z :: rest ∧
      x.a₁ + 4*y.a₁ + z.a₁ = 0 ∧ x.a₂ + 4*y.a₂ + z.a₂ = 0 ∧
      1 / (2*(1+Real.sqrt (1+(t.label:ℝ)/d))) <
        ((x.b + 4*y.b + z.b : Int) : ℝ) / ((6*unitScale : Int) : ℝ) := by
  simp only [knotsOK, Bool.and_eq_true, decide_eq_true_eq] at hk
  have hok : tableOK d t = true := List.all_eq_true.mp hk.2 t ht
  simp only [tableOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hd : 0 < d := hk.1.1
  have hm : 0 < t.label := hok.1.1.1.2
  have hc := hok.2
  match he : t.rows.drop 14 with
  | [] | [_] | [_,_] =>
      rw [he] at hc
      contradiction
  | x :: y :: z :: rest =>
      rw [he] at hc
      simp only [centerOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      refine ⟨x,y,z,rest,rfl,hc.1.1.1,hc.1.1.2,?_⟩
      exact center_margin (by exact_mod_cast hc.1.2) (by norm_num [unitScale])
        (by exact_mod_cast hm) (by exact_mod_cast hd) (by exact_mod_cast hc.2)

/-! ### The normalized second derivative and strict concavity -/
open Set Filter
open scoped Topology

def correction (k t : ℝ) : ℝ :=
  Real.sqrt t ^ 2 * (1 - Real.sqrt t) / (1 - k * Real.sqrt t)

def correctionSlope (k t : ℝ) : ℝ :=
  (1 - Real.sqrt t) / (1 - k * Real.sqrt t) +
  (k - 1) * Real.sqrt t / (2 * (1 - k * Real.sqrt t)^2)

/-- F_m(√t), with the two profile values fixed. -/
def profile (k h s a b t : ℝ) : ℝ :=
  Real.sqrt t * (1 - Real.sqrt t) + s * (a * correction k t + b * correction h t)

def profileSlope (k h s a b t : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt t) - 1) +
  s * (a * correctionSlope k t + b * correctionSlope h t)

theorem correction_deriv {k t : ℝ} (ht : 0 < t) (hk : 1 - k * Real.sqrt t ≠ 0) :
    HasDerivAt (correction k) (correctionSlope k t) t := by
  have hs := Real.hasDerivAt_sqrt ht.ne'
  have hpos := (Real.sqrt_pos.mpr ht).ne'
  refine (((hs.pow 2).mul (hs.const_sub 1)).div
    ((hs.const_mul k).const_sub 1) hk).congr_deriv ?_
  unfold correctionSlope
  generalize Real.sqrt t = y at hpos hk ⊢
  field_simp [hpos,hk]
  ring

theorem correctionSlope_deriv {k t : ℝ} (ht : 0 < t) (hk : 1 - k * Real.sqrt t ≠ 0) :
    HasDerivAt (correctionSlope k) (-Q k (Real.sqrt t) / (4 * Real.sqrt t ^ 3)) t := by
  have hs := Real.hasDerivAt_sqrt ht.ne'
  have hpos := (Real.sqrt_pos.mpr ht).ne'
  have hd := (hs.const_mul k).const_sub 1
  have h₁ := (hs.const_sub 1).div hd hk
  have h₂ := (hs.const_mul (k-1)).div ((hd.pow 2).const_mul 2)
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 hk))
  refine (h₁.add h₂).congr_deriv ?_
  unfold Q
  generalize Real.sqrt t = y at hpos hk ⊢
  field_simp [hpos,hk]
  ring

theorem profile_deriv {k h t : ℝ} (s a b : ℝ) (ht : 0 < t)
    (hk : 1 - k * Real.sqrt t ≠ 0) (hh : 1 - h * Real.sqrt t ≠ 0) :
    HasDerivAt (profile k h s a b) (profileSlope k h s a b t) t := by
  have hs := Real.hasDerivAt_sqrt ht.ne'
  have hpos := (Real.sqrt_pos.mpr ht).ne'
  have hg : HasDerivAt (fun z => Real.sqrt z * (1 - Real.sqrt z))
      (1 / (2 * Real.sqrt t) - 1) t := by
    refine (hs.mul (hs.const_sub 1)).congr_deriv ?_
    generalize Real.sqrt t = y at hpos ⊢
    field_simp [hpos]
    ring
  exact hg.add ((((correction_deriv ht hk).const_mul a).add
    ((correction_deriv ht hh).const_mul b)).const_mul s)

theorem profileSlope_deriv {k h t : ℝ} (s a b : ℝ) (ht : 0 < t)
    (hk : 1 - k * Real.sqrt t ≠ 0) (hh : 1 - h * Real.sqrt t ≠ 0) :
    HasDerivAt (profileSlope k h s a b)
      (-(1 + s * (a * Q k (Real.sqrt t) + b * Q h (Real.sqrt t))) /
       (4 * Real.sqrt t ^ 3)) t := by
  have hs := Real.hasDerivAt_sqrt ht.ne'
  have hpos := (Real.sqrt_pos.mpr ht).ne'
  have hg : HasDerivAt (fun z => 1 / (2 * Real.sqrt z) - 1)
      (-1 / (4 * Real.sqrt t ^ 3)) t := by
    refine (((hasDerivAt_const t (1:ℝ)).div (hs.const_mul 2)
      (mul_ne_zero two_ne_zero hpos)).sub_const 1).congr_deriv ?_
    generalize Real.sqrt t = y at hpos ⊢
    field_simp [hpos]
    ring
  refine (hg.add ((((correctionSlope_deriv ht hk).const_mul a).add
    ((correctionSlope_deriv ht hh).const_mul b)).const_mul s)).congr_deriv ?_
  ring

theorem profile_strictConcave {k h s a b : ℝ} (hk : k ∈ Ico (0:ℝ) 1)
    (hh : h ∈ Ico (0:ℝ) 1)
    (hq : ∀ y ∈ Icc (0:ℝ) 1, 0 < 1 + s*(a*Q k y + b*Q h y)) :
    StrictConcaveOn ℝ (Icc (0:ℝ) 1) (profile k h s a b) := by
  have hroot {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : Real.sqrt x ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx.2
  have hd {r x : ℝ} (hr : r ∈ Ico (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
      1 - r * Real.sqrt x ≠ 0 := by
    have hr' : r * Real.sqrt x < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hroot hx) hr.1) (by simpa using hr.2)
    exact (sub_pos.mpr hr').ne'
  have hs : ContinuousOn Real.sqrt (Icc (0:ℝ) 1) := Real.continuous_sqrt.continuousOn
  have hc {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) :
      ContinuousOn (correction r) (Icc (0:ℝ) 1) :=
    ((hs.pow 2).mul (continuousOn_const.sub hs)).div
      (continuousOn_const.sub (continuousOn_const.mul hs)) (fun _ hx => hd hr hx)
  have hcont : ContinuousOn (profile k h s a b) (Icc (0:ℝ) 1) :=
    (hs.mul (continuousOn_const.sub hs)).add
      (continuousOn_const.mul ((continuousOn_const.mul (hc hk)).add
          (continuousOn_const.mul (hc hh))))
  refine strictConcaveOn_of_deriv2_neg (convex_Icc _ _) hcont ?_
  rw [interior_Icc]
  intro x hx
  have he : deriv (profile k h s a b) =ᶠ[𝓝 x] profileSlope k h s a b := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    have hz' : z ∈ Icc (0:ℝ) 1 := ⟨hz.1.le,hz.2.le⟩
    exact (profile_deriv s a b hz.1 (hd hk hz') (hd hh hz')).deriv
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.le⟩
  have h₂ := (profileSlope_deriv s a b hx.1 (hd hk hx') (hd hh hx')).congr_of_eventuallyEq he
  change deriv (deriv (profile k h s a b)) x < 0
  rw [h₂.deriv]
  exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (hq (Real.sqrt x) ⟨Real.sqrt_nonneg _,hroot hx'⟩))
    (mul_pos (by norm_num) (pow_pos (Real.sqrt_pos.mpr hx.1) 3))

theorem k_strictConcave {s t : Table} (hst : (s,t) ∈ kTables.zip kTables.tail)
    {ι : Type*} [Fintype ι] (c : ι → Row × Row) (ω : ι → ℝ)
    (hc : ∀ i, c i ∈ s.rows.zip t.rows) (hω : ∀ i, 0 ≤ ω i) (hω' : ∑ i, ω i = 1)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    StrictConcaveOn ℝ (Icc (0:ℝ) 1)
      (profile (30/100) (85/100) (parameter s t 1000 w)
        (weighted c ω Row.a₁ w) (weighted c ω Row.a₂ w)) := by
  refine profile_strictConcave ?_ ?_ ?_
  · norm_num [mem_Ico]
  · norm_num [mem_Ico]
  intro y hy
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 108316/1000000)
    (k_curvature hst c ω hc hω hω' hw hw' hy.1 hy.2)

theorem g_strictConcave {s t : Table} (hst : (s,t) ∈ gTables.zip gTables.tail)
    {ι : Type*} [Fintype ι] (c : ι → Row × Row) (ω : ι → ℝ)
    (hc : ∀ i, c i ∈ s.rows.zip t.rows) (hω : ∀ i, 0 ≤ ω i) (hω' : ∑ i, ω i = 1)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    StrictConcaveOn ℝ (Icc (0:ℝ) 1)
      (profile (50/100) (94/100) (parameter s t 100000 w)
        (weighted c ω Row.a₁ w) (weighted c ω Row.a₂ w)) := by
  refine profile_strictConcave ?_ ?_ ?_
  · norm_num [mem_Ico]
  · norm_num [mem_Ico]
  intro y hy
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 113888/1000000)
    (g_curvature hst c ω hc hω hω' hw hw' hy.1 hy.2)

end NoiseStability.Certificates
end
end


/- Module Eligibility -/
section
/-!
# Excluding the two-bit OR in the small-parameter family

We use the OR of the two most significant coordinates. This suffices because
the same OR restricts to the corresponding OR in both sections, and the only
excluded sorted OR in the six-bit check is the one on those coordinates.

The conditional theorem at the end uses a concrete induction class. It
isolates the small-cube, radial, annulus and profile checks in `Checks`.
-/

noncomputable section

namespace NoiseStability.Bridge

open Second (prepend)
open Split (Profiles)

variable {n : ℕ} {ρ : ℝ}

/-- Extend by dummy coordinates of lower significance. -/
def extendBy (g : Cube n → ℝ) : (k : ℕ) → Cube (n+k) → ℝ
  | 0, y => g y
  | k+1, y => extendBy g k (fun i => y i.succ)

theorem extendBy_prepend (g : Cube n → ℝ) (k : ℕ) (b : Bool) (y : Cube (n+k)) :
    extendBy g (k+1) (prepend b y) = extendBy g k y := by
  simp only [extendBy, Second.prepend_succ]

theorem extendBy_boolean {g : Cube n → ℝ} (hg : Boolean g) (k : ℕ) :
    Boolean (extendBy g k) := by
  induction k with
  | zero => exact hg
  | succ k ih => exact fun y => ih (fun i => y i.succ)

theorem extendBy_avg (g : Cube n → ℝ) (k : ℕ) :
    avg (extendBy g k) = avg g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Second.avg_split]
    simp only [extendBy_prepend, ih]
    ring

def or₂ (y : Cube 2) : ℝ := if y 0 || y 1 then 1 else 0

def topOR : (n : ℕ) → Cube (n+2) → ℝ
  | 0, y => or₂ y
  | k+1, y => topOR k (fun i => y i.succ)

theorem topOR_prepend (k : ℕ) (b : Bool) (y : Cube (k+2)) :
    topOR (k+1) (prepend b y) = topOR k y := by
  simp only [topOR, Second.prepend_succ]

theorem topOR_boolean (k : ℕ) : Boolean (topOR k) := by
  induction k with
  | zero =>
    intro y
    change or₂ y = 0 ∨ or₂ y = 1
    unfold or₂
    split <;> simp
  | succ k ih => exact fun y => ih (fun i => y i.succ)

theorem topOR_avg (k : ℕ) : avg (topOR k) = 3/4 := by
  induction k with
  | zero =>
    have e (b c : Bool) (y : Cube 0) :
        topOR 0 (prepend b (prepend c y)) = if b || c then 1 else 0 := by
      change or₂ (prepend b (prepend c y)) = _
      simp only [or₂, show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,
        Second.prepend_zero, Second.prepend_succ]
    rw [Second.avg_split, Second.avg_split, Second.avg_split (fun y => topOR 0 (prepend true y))]
    norm_num [e, avg_const]
  | succ k ih =>
    rw [Second.avg_split]
    simp only [topOR_prepend, ih]
    ring

def dist (f g : Cube n → ℝ) : ℝ := avg (fun y => |f y - g y|)

theorem dist_means (f g : Cube n → ℝ) :
    avg f - avg g ≤ dist f g ∧ avg g - avg f ≤ dist f g := by
  unfold dist
  rw [← avg_sub, ← avg_sub]
  constructor
  · exact avg_mono (fun y => le_abs_self _)
  · exact avg_mono (fun y => by rw [abs_sub_comm]; exact le_abs_self _)

theorem dist_triangle (f g h : Cube n → ℝ) :
    dist f h ≤ dist f g + dist g h := by
  unfold dist
  rw [← avg_add]
  exact avg_mono (fun y => abs_sub_le _ _ _)

theorem dist_ordered {f g : Cube n → ℝ} (h : ∀ y, g y ≤ f y) :
    dist f g = avg f - avg g := by
  unfold dist
  rw [← avg_sub]
  apply congrArg avg
  funext y
  exact abs_of_nonneg (sub_nonneg.mpr (h y))

/-- The OR of the last two bits remains unchanged under either restriction. -/
theorem dist_section {f : Cube (n+3) → ℝ} (hm : Monotone f) :
    dist f (topOR (n+1)) ≤ dist (upper f) (topOR n) + width f ∧
    dist f (topOR (n+1)) ≤ dist (lower f) (topOR n) + width f := by
  have he : dist f (topOR (n+1)) =
      (dist (lower f) (topOR n) + dist (upper f) (topOR n)) / 2 := by
    unfold dist
    rw [Second.avg_split]
    simp only [topOR_prepend, lower, upper]
  have hu : dist (upper f) (lower f) = 2 * width f := by
    rw [dist_ordered (sections_ordered hm)]
    unfold width
    ring
  have hl : dist (lower f) (upper f) = 2 * width f := by
    rw [← hu]
    unfold dist
    apply congrArg avg
    funext y
    exact abs_sub_comm _ _
  constructor
  · linarith only [he,hl,dist_triangle (lower f) (upper f) (topOR n)]
  · linarith only [he,hu,dist_triangle (upper f) (lower f) (topOR n)]

/-! ## Five independent signs outside the two defining bits -/

theorem conditional_walk (g : Cube n → ℝ) (k : ℕ) (φ : ℝ → ℝ → ℝ) (a : ℝ) :
    avg (fun y => φ (extendBy g k y) (a + signSum n k y)) =
      avg (fun y => walk (φ (g y)) k a) := by
  induction k generalizing a with
  | zero => simp only [extendBy, signSum, add_zero, walk]; rfl
  | succ k ih =>
    have he (b : Bool) (y : Cube (n+k)) :
        φ (extendBy g (k+1) (prepend b y)) (a + signSum n (k+1) (prepend b y)) =
          φ (extendBy g k y) (a + sign b + signSum n k y) := by
      simp only [extendBy_prepend, signSum, Second.prepend_zero, Second.prepend_succ, add_assoc]
    rw [Second.avg_split]
    simp only [he, walk]
    have hav (u v : Cube n → ℝ) :
        avg (fun y => (u y + v y)/2) = (avg u + avg v) / 2 := by
      rw [← avg_add]
      simp only [avg, div_eq_mul_inv, ← Finset.sum_mul]
      ring
    rw [hav, ← ih (a + sign false), ← ih (a + sign true)]
    rfl

private def tail (z w : ℝ) : ℝ :=
  if z = 1 then w + max (-w-3) 0 else max (w-3) 0

private theorem tail_bound (z t w : ℝ) (hz : z = 0 ∨ z = 1) (ht : t = 0 ∨ t = 1) :
    t * w ≤ 3 * |t-z| + tail z w := by
  rcases hz with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num [tail]
  all_goals linarith only [le_max_right (w-3) 0, le_max_left (w-3) 0,
    le_max_right (-w-3) 0, le_max_left (-w-3) 0]

set_option maxHeartbeats 500000 in
private theorem tail_five (z : ℝ) (hz : z = 0 ∨ z = 1) :
    walk (tail z) 5 0 = 2/32 := by
  rcases hz with rfl | rfl <;> norm_num [walk, sign, tail, max_def]

private theorem avg_tail {g : Cube n → ℝ} (hg : Boolean g) :
    avg (fun y => tail (extendBy g 5 y) (signSum n 5 y)) = 2/32 := by
  have he := conditional_walk g 5 tail 0
  simp only [zero_add] at he
  rw [he, ← avg_const n (2/32)]
  apply congrArg avg
  funext y
  exact tail_five _ (hg y)

theorem width_five {f : Cube (n+5) → ℝ} {g : Cube n → ℝ} (hf : Boolean f)
    (hs : Shifted f) (hg : Boolean g) :
    5 * width f ≤ 3 * dist f (extendBy g 5) + 2/32 := by
  have ha : 5 * width f ≤ avg (fun y => f y * signSum n 5 y) := by
    simpa only [Nat.cast_ofNat] using
      aggregate (n+5) n 5 f (width f) (fun y => y) (least_of_shifted hs)
  refine ha.trans ?_
  unfold dist
  rw [← avg_tail hg, ← avg_mul, ← avg_add]
  exact avg_mono (fun y => tail_bound _ _ _ (extendBy_boolean hg 5 y) (hf y))

theorem width_or {f : Cube (n+7) → ℝ} (hf : Boolean f) (hs : Shifted f) :
    5 * width f ≤ 3 * dist f (topOR (n+5)) + 2/32 :=
  width_five hf hs (topOR_boolean n)

def Eligible (small : Bool) : {n : ℕ} → (Cube n → ℝ) → Prop
  | 0, _ => True
  | 1, _ => True
  | k+2, f => small = true → 1/80 ≤ dist f (topOR k)

theorem eligible_balanced {f : Cube n → ℝ} (hb : Balanced f) (small : Bool) :
    Eligible small f := by
  cases n with
  | zero => trivial
  | succ k =>
    cases k with
    | zero => trivial
    | succ k =>
      change small = true → 1/80 ≤ dist f (topOR k)
      intro _
      have he := (dist_means f (topOR k)).2
      rw [topOR_avg, show avg f = 1/2 from hb] at he
      linarith only [he]

theorem eligible_children {f : Cube (n+7) → ℝ} (hf : Boolean f) (hm : Monotone f)
    (hs : Shifted f) (hd : 1/16 ≤ dist f (topOR (n+5))) :
    1/80 ≤ dist (upper f) (topOR (n+4)) ∧ 1/80 ≤ dist (lower f) (topOR (n+4)) := by
  obtain ⟨hu,hl⟩ := dist_section (n := n+4) hm
  have hw := width_or (n := n) hf hs
  constructor <;> linarith only [hd,hu,hl,hw]

/-! ## The sharp elementary lower estimate for the two-bit OR -/

def Y (ρ : ℝ) (f : Cube n → ℝ) : ℝ := (half ρ f - avg f) / s ρ

private theorem noise_const (ρ c : ℝ) (x : Cube n) :
    noise ρ (fun _ => c) x = c := by
  unfold noise
  rw [← Finset.sum_mul, weight_sum, one_mul]

private theorem score_or₂ (ρ : ℝ) :
    half ρ or₂ = (Real.sqrt (1 - (1 - flip ρ)^2) +
      2 * Real.sqrt (1 - flip ρ * (1 - flip ρ)) + Real.sqrt (1 - (flip ρ)^2)) / 4 := by
  have hu : upper or₂ = (fun _ => 1) := by
    funext y
    simp [upper,or₂]
  have hl : lower or₂ = coordinate 0 true := by
    funext y
    simp only [lower, or₂, show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,
      Second.prepend_zero, Second.prepend_succ, coordinate, Bool.false_or]
  have h₀ (x : Cube 0) : noise ρ or₂ (prepend false (prepend false x)) =
      1 - (1 - flip ρ)^2 := by
    rw [noise_lower,hl,hu,noise_const,noise_coordinate,Second.prepend_zero]
    simp [bitWeight,flip]
    ring
  have h₁ (x : Cube 0) : noise ρ or₂ (prepend false (prepend true x)) =
      1 - flip ρ * (1 - flip ρ) := by
    rw [noise_lower,hl,hu,noise_const,noise_coordinate,Second.prepend_zero]
    simp [bitWeight,flip]
    ring
  have h₂ (x : Cube 0) : noise ρ or₂ (prepend true (prepend false x)) =
      1 - flip ρ * (1 - flip ρ) := by
    rw [noise_upper,hl,hu,noise_const,noise_coordinate,Second.prepend_zero]
    simp [bitWeight,flip]
    ring
  have h₃ (x : Cube 0) : noise ρ or₂ (prepend true (prepend true x)) =
      1 - (flip ρ)^2 := by
    rw [noise_upper,hl,hu,noise_const,noise_coordinate,Second.prepend_zero]
    simp [bitWeight,flip]
    ring
  unfold half score
  rw [Second.avg_split, Second.avg_split,
    Second.avg_split (fun y => Real.sqrt (noise ρ or₂ (prepend true y)))]
  simp only [h₀,h₁,h₂,h₃,avg_const]
  ring

theorem half_topOR (ρ : ℝ) (n : ℕ) : half ρ (topOR n) = half ρ or₂ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hu : upper (topOR (k+1)) = topOR k := funext (topOR_prepend k true)
    have hl : lower (topOR (k+1)) = topOR k := funext (topOR_prepend k false)
    have hp (x : Cube (k+2)) : noise ρ (topOR (k+1)) (prepend true x) =
        noise ρ (topOR k) x := by rw [noise_upper,hu,hl]; ring
    have hm (x : Cube (k+2)) : noise ρ (topOR (k+1)) (prepend false x) =
        noise ρ (topOR k) x := by rw [noise_lower,hu,hl]; ring
    rw [← ih]
    unfold half score
    rw [Second.avg_split]
    simp only [hp,hm]
    ring

private theorem radical_lower {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/4) :
    1 - z/2 - z^2 ≤ Real.sqrt (1-z) := by
  have hl : 0 ≤ 1 - z/2 - z^2 := by nlinarith
  rw [Real.le_sqrt hl (by linarith : 0 ≤ 1-z)]
  have hq : 0 ≤ 7/4 - z - z^2 := by nlinarith
  linarith only [mul_nonneg (sq_nonneg z) hq]

/-- A lower bound on the OR score on the full range of the second family. -/
theorem or_score_lower (hρ : 0 < ρ) (hρ' : ρ < 1) (hs' : s ρ ≤ 7/100) (n : ℕ) :
    Real.sqrt 2 / 8 - s ρ / 16 ≤ Y ρ (topOR n) := by
  obtain ⟨hs,hp,hp',he⟩ := param_facts hρ hρ'
  have hp₁ : flip ρ ≤ 1/2 := by unfold flip; linarith
  have hp₂ : flip ρ ≤ 1/100 := by
    nlinarith only [hs,hs',hp,he,mul_nonneg hp (sub_nonneg.mpr hp₁)]
  have hz : 0 ≤ flip ρ * (1 - flip ρ) := mul_nonneg hp (sub_nonneg.mpr hp')
  have hz' : flip ρ * (1 - flip ρ) ≤ flip ρ := by nlinarith
  have hm := radical_lower hz (by linarith : flip ρ * (1-flip ρ) ≤ 1/4)
  have hw : 1 - flip ρ^2 ≤ Real.sqrt (1 - flip ρ^2) := by
    have h : 0 ≤ 1 - flip ρ^2 := by nlinarith
    rw [Real.le_sqrt h h]
    linarith only [mul_nonneg h (sq_nonneg (flip ρ))]
  have hr : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hb : 0 ≤ 1 - 3 * s ρ * Real.sqrt 2 - 9 * flip ρ^2 := by
    nlinarith only [hp,hp₂,hs,hs',mul_le_mul_of_nonneg_left hr hs.le]
  have hv : s ρ * Real.sqrt 2 / 2 + 3 * flip ρ^2 ≤
      Real.sqrt (1 - (1 - flip ρ)^2) := by
    rw [Real.le_sqrt (by positivity) (by nlinarith : 0 ≤ 1 - (1 - flip ρ)^2)]
    have hs₂ : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    linarith only [he,mul_nonneg (sq_nonneg (flip ρ)) hb,
      congrArg (fun z : ℝ => s ρ ^ 2 * z) hs₂]
  have hh : (flip ρ * (1 - flip ρ))^2 ≤ flip ρ^2 := by nlinarith only [hz,hz']
  unfold Y
  rw [half_topOR,topOR_avg,score_or₂, le_div_iff₀ hs]
  linarith only [he,hm,hw,hv,hh]

private theorem correction_nonneg {k a : ℝ} (hk : Split.Admissible k)
    (ha' : a ≤ 1) : 0 ≤ Split.g k a := by
  unfold Split.g
  have hd : k * a ≤ 1 := (mul_le_of_le_one_right hk.1.le ha').trans hk.2.le
  exact div_nonneg (mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha')) (sub_nonneg.mpr hd)

/-- Positive correction coefficients allow the radial and annulus estimates
to be applied to a function satisfying the difficult branch of the induction. -/
theorem Y_le_profile (hρ : 0 < ρ) (hρ' : ρ < 1) {P : Profiles}
    (hk : Split.Admissible P.k₁ ∧ Split.Admissible P.k₂) {f : Cube n → ℝ}
    (hf : Boolean f) (hpos : 0 ≤ P.A₁ (avg f) ∧ 0 ≤ P.A₂ (avg f))
    (hh : payment ρ P f ≤ s ρ * P.B (avg f)) : Y ρ f ≤ P.B (avg f) := by
  have hs := (param_facts hρ hρ').1
  unfold Y
  rw [div_le_iff₀ hs, mul_comm (P.B _)]
  refine le_trans ?_ hh
  change avg (roots ρ f) - avg f ≤ payment ρ P f
  rw [← avg_noise ρ f, ← avg_sub]
  unfold payment
  apply avg_mono
  intro y
  have hr' : roots ρ f y ≤ 1 :=
    (Real.sqrt_le_left zero_le_one).mpr (by
      rw [one_pow]
      exact (noise_mem (by linarith : -1 ≤ ρ) hρ'.le hf.mem y).2)
  have h := mul_nonneg hs.le (add_nonneg
    (mul_nonneg hpos.1 (correction_nonneg hk.1 hr'))
    (mul_nonneg hpos.2 (correction_nonneg hk.2 hr')))
  change roots ρ f y - noise ρ f y ≤ roots ρ f y * (1 - roots ρ f y) +
    s ρ * (P.A₁ (avg f) * Split.g P.k₁ (roots ρ f y) +
      P.A₂ (avg f) * Split.g P.k₂ (roots ρ f y))
  linarith only [h,roots_sq hρ hρ' hf y]

/-! ## Reduction of the base cases to exactly six bits -/

def pad (f : Cube n → ℝ) : Cube (n+1) → ℝ := fun y => f (fun i => y i.succ)

theorem pad_prepend (f : Cube n → ℝ) (b : Bool) (y : Cube n) : pad f (prepend b y) = f y := by
  simp only [pad,Second.prepend_succ]

theorem pad_avg (f : Cube n → ℝ) : avg (pad f) = avg f := by
  rw [Second.avg_split]
  simp only [pad_prepend]
  ring

theorem pad_boolean {f : Cube n → ℝ} (hf : Boolean f) : Boolean (pad f) :=
  fun y => hf (fun i => y i.succ)

theorem pad_mono {f : Cube n → ℝ} (hm : Monotone f) : Monotone (pad f) :=
  fun _ _ h => hm (fun i => h i.succ)

theorem pad_shifted {f : Cube n → ℝ} (hm : Monotone f) (hs : Shifted f) :
    Shifted (pad f) := by
  intro i j hij y hi hj
  cases j using Fin.cases with
  | zero => exact False.elim ((not_le_of_gt hij) (Fin.zero_le i))
  | succ j =>
    cases i using Fin.cases with
    | zero =>
      apply hm
      intro k
      by_cases he : k = j
      · subst k
        simp [hi,hj]
      · have hn : k.succ ≠ j.succ := fun h => he (Fin.succ_injective n h)
        simp only [exchange,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k) hn,le_refl]
    | succ i =>
      have he : (fun k : Fin n => exchange i.succ j.succ y k.succ) =
          exchange i j (fun k => y k.succ) := by
        funext k
        simp only [exchange,Equiv.swap_apply_def,(Fin.succ_injective n).eq_iff]
        split_ifs <;> rfl
      unfold pad
      rw [he]
      exact hs i j (by simpa using hij) (fun k => y k.succ) hi hj

theorem dictator_of_pad {f : Cube n → ℝ} (hd : Dictator (pad f)) : Dictator f := by
  obtain ⟨i,b,h⟩ := hd
  cases i using Fin.cases with
  | zero =>
    let x : Cube n := fun _ => false
    have h₁ := h (prepend b x)
    have h₂ := h (prepend (!b) x)
    cases b <;> simp [pad_prepend] at h₁ h₂ <;> linarith only [h₁,h₂]
  | succ i =>
    refine ⟨i,b,?_⟩
    intro y
    simpa only [pad_prepend,Second.prepend_succ] using h (prepend true y)

theorem pad_payment (ρ : ℝ) (P : Profiles) (f : Cube n → ℝ) :
    payment ρ P (pad f) = payment ρ P f := by
  have hu : upper (pad f) = f := funext (pad_prepend f true)
  have hl : lower (pad f) = f := funext (pad_prepend f false)
  have hp (x : Cube n) : noise ρ (pad f) (prepend true x) = noise ρ f x := by
    rw [noise_upper,hu,hl]
    ring
  have hm (x : Cube n) : noise ρ (pad f) (prepend false x) = noise ρ f x := by
    rw [noise_lower,hu,hl]
    ring
  unfold payment
  rw [pad_avg, Second.avg_split]
  simp only [hp,hm]
  ring

private theorem avg_one_bit {f : Cube 1 → ℝ} (hf : Boolean f) :
    avg f ≤ 1/2 ∨ avg f = 1 := by
  let x : Cube 0 := fun _ => false
  have hc (b : Bool) : avg (fun y => f (prepend b y)) = f (prepend b x) := by
    have he : (fun y : Cube 0 => f (prepend b y)) = (fun _ => f (prepend b x)) := by
      funext y
      rw [show y = x from funext (fun i => Fin.elim0 i)]
    rw [he,avg_const]
  rw [Second.avg_split, hc, hc]
  rcases hf (prepend false x) with h | h <;>
    rcases hf (prepend true x) with h' | h' <;> norm_num [h,h']

theorem pad_eligible {f : Cube n → ℝ} (hf : Boolean f) {small : Bool}
    (hc : Eligible small f) : Eligible small (pad f) := by
  cases n with
  | zero => trivial
  | succ k =>
    cases k with
    | zero =>
      change small = true → 1/80 ≤ dist (pad f) (topOR 0)
      intro _
      obtain ⟨h₁,h₂⟩ := dist_means (pad f) (topOR 0)
      rw [topOR_avg,pad_avg] at h₁ h₂
      rcases avg_one_bit hf with h | h <;> linarith only [h,h₁,h₂]
    | succ k =>
      change small = true → 1/80 ≤ dist f (topOR k) at hc
      change small = true → 1/80 ≤ dist (pad f) (topOR (k+1))
      intro ht
      have he : dist (pad f) (topOR (k+1)) = dist f (topOR k) := by
        unfold dist
        rw [Second.avg_split]
        simp only [pad_prepend,topOR_prepend]
        ring
      rw [he]
      exact hc ht

/-- The sole verification with a dimension bound takes place on six bits. -/
def BaseSix (ρ : ℝ) (P : Profiles) (small : Bool) : Prop :=
  ∀ f : Cube 6 → ℝ, Boolean f → Monotone f → Shifted f → Eligible small f →
    ¬Dictator f → s ρ * P.B (avg f) ≤ payment ρ P f

theorem base_of_six {P : Profiles} {small : Bool} (hb : BaseSix ρ P small)
    {f : Cube n → ℝ} (hn : n ≤ 6) (hf : Boolean f) (hm : Monotone f) (hs : Shifted f)
    (hc : Eligible small f) (hd : ¬Dictator f) : s ρ * P.B (avg f) ≤ payment ρ P f := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k generalizing n with
  | zero =>
    rw [Nat.add_zero] at hk
    subst n
    exact hb _ hf hm hs hc hd
  | succ k ih =>
    have hk' : 6 = n+1+k := by rw [Nat.succ_add]; exact hk
    have he := ih (n := n+1) (f := pad f) (hk := hk')
      (pad_boolean hf) (pad_mono hm) (pad_shifted hm hs)
      (pad_eligible hf hc) (fun h => hd (dictator_of_pad h))
    rwa [pad_avg,pad_payment] at he

/-! ## Concrete hypotheses for the two spline families -/

/-- The corrections are constant and the bound is affine on a closed interval. -/
def Straight (P : Profiles) (l u : ℝ) : Prop :=
  ∃ a b c e : ℝ, ∀ m, l ≤ m → m ≤ u →
    P.B m = a + b*m ∧ P.A₁ m = c ∧ P.A₂ m = e

theorem affine_of_straight {P : Profiles} {l u m x : ℝ} (h : Straight P l u)
    (hx : 0 ≤ x) (hl : l ≤ m-x) (hu : m+x ≤ u) : AffinePiece P m x := by
  obtain ⟨a,b,c,e,h⟩ := h
  obtain ⟨hm,h₁,h₂⟩ := h m (by linarith) (by linarith)
  obtain ⟨hm',h₁',h₂'⟩ := h (m+x) (by linarith) hu
  obtain ⟨hm'',h₁'',h₂''⟩ := h (m-x) hl (by linarith)
  exact ⟨by rw [hm',hm'',hm]; ring, h₁'.trans h₁.symm, h₁''.trans h₁.symm,
    h₂'.trans h₂.symm, h₂''.trans h₂.symm⟩

theorem affine_of_ends {P : Profiles} (h₀ : Straight P 0 (1/200))
    (h₁ : Straight P (199/200) 1) (m x : ℝ) (hx : 0 < x) (hc : x ≤ cap7 m)
    (he : m < 1/400 ∨ 399/400 < m) : AffinePiece P m x := by
  unfold cap7 at hc
  have hu : x ≤ min m (1-m) := by
    have h := (le_div_iff₀ (by norm_num : (0:ℝ) < 7)).1 hc
    have h' : x*7 ≤ 7 * min m (1-m) := h.trans (min_le_left _ _)
    linarith only [h']
  obtain ⟨hm,hc'⟩ := le_min_iff.mp hu
  rcases he with he | he
  · exact affine_of_straight h₀ hx.le (by linarith) (by linarith)
  · exact affine_of_straight h₁ hx.le (by linarith) (by linarith)

/-- The three lines in the radial comparison. -/
def Lines (m y : ℝ) : Prop :=
  (55/100 ≤ m → m ≤ 63/100 → y ≤ 246/1000 - 205/1000*(m-56/100)) ∧
  (63/100 ≤ m → m ≤ 85/100 →
    y ≤ min (182/1000 - 52/100*(m-75/100)) (219/1000 - 31/100*(m-67/100))) ∧
  (86/100 ≤ m → m ≤ 91/100 → y ≤ 105/1000 - 65/100*(m-88/100))

/-- Numerical and analytic inputs for a fixed correlation. No compression
or closure assumption is needed. The annulus and radial bounds are used
only when the second family is selected. -/
structure Checks (ρ : ℝ) where
  P : Profiles
  small : Bool
  regime : Regime ρ P small
  center₁ : P.A₁ (1/2) = 0
  center₂ : P.A₂ (1/2) = 0
  surplus : 0 < delta ρ P
  left : Straight P 0 (1/200)
  right : Straight P (199/200) 1
  concave : ∀ m a b t : ℝ, 0 ≤ m → m ≤ 1 → 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
    0 ≤ t → t ≤ 1 →
    (1-t) * value ρ P m a + t * value ρ P m b ≤ value ρ P m ((1-t)*a + t*b)
  base : BaseSix ρ P small
  feasible : ∀ m x : ℝ, 1/400 ≤ m → m ≤ 399/400 → 0 < x → Guard small m x →
    ∃ K Q : ℝ, 0 < K ∧ 2 * s ρ * x * |Q| ≤ 1 - K * x ^ 2 ∧
      Split.WholeSquare (state ρ m x K Q) P
  slope : ℝ
  gain : ℝ
  positive : small = true → ∀ m : ℝ,
    (55/100 ≤ m ∧ m ≤ 85/100) ∨ (86/100 ≤ m ∧ m ≤ 91/100) →
      0 ≤ P.A₁ m ∧ 0 ≤ P.A₂ m
  lines : small = true → ∀ m : ℝ, Lines m (P.B m)
  or_line : small = true → ∀ m : ℝ, 11/16 ≤ m → m ≤ 13/16 →
    P.B m < 176776/1000000 - s ρ / 16 - slope * (m-3/4) + gain
  radial : small = true → ∀ {n : ℕ} (f : Cube (n+7) → ℝ), Boolean f → Monotone f →
    Shifted f → Lines (avg f) (Y ρ f) → Extra true (avg f) (width f)
  annulus : small = true → ∀ {n : ℕ} (f : Cube (n+7) → ℝ), Boolean f → Monotone f →
    Shifted f → 1/80 ≤ dist f (topOR (n+5)) → dist f (topOR (n+5)) ≤ 1/16 →
      Y ρ (topOR (n+5)) - slope * (avg f - 3/4) + gain ≤ Y ρ f

namespace Checks

theorem poles (C : Checks ρ) : Split.Admissible C.P.k₁ ∧ Split.Admissible C.P.k₂ := by
  have h := C.regime
  unfold Regime at h
  split at h <;> obtain ⟨_, _, h₁, h₂⟩ := h <;> rw [h₁, h₂] <;> norm_num [Split.Admissible]

private theorem radial_input (hρ : 0 < ρ) (hρ' : ρ < 1) (C : Checks ρ)
    (hs : C.small = true) {f : Cube n → ℝ} (hf : Boolean f)
    (hh : payment ρ C.P f ≤ s ρ * C.P.B (avg f)) : Lines (avg f) (Y ρ f) := by
  have he := C.lines hs (avg f)
  have h := fun hpos => Y_le_profile hρ hρ' C.poles hf (C.positive hs (avg f) hpos) hh
  refine ⟨fun hl hu => ?_, fun hl hu => ?_, fun hl hu => ?_⟩
  · exact (h (.inl ⟨hl, by linarith⟩)).trans (he.1 hl hu)
  · exact (h (.inl ⟨by linarith,hu⟩)).trans (he.2.1 hl hu)
  · exact (h (.inr ⟨hl,hu⟩)).trans (he.2.2 hl hu)

/-- The exclusions force the parent to be outside the entire OR annulus. -/
theorem outside (hρ : 0 < ρ) (hρ' : ρ < 1) (C : Checks ρ) (hsmall : C.small = true)
    {f : Cube (n+7) → ℝ} (hf : Boolean f) (hm : Monotone f) (hs : Shifted f)
    (hd : 1/80 ≤ dist f (topOR (n+5))) (hh : payment ρ C.P f ≤ s ρ * C.P.B (avg f)) :
    1/16 ≤ dist f (topOR (n+5)) := by
  by_contra! hnear
  obtain ⟨h₁,h₂⟩ := dist_means f (topOR (n+5))
  rw [topOR_avg] at h₁ h₂
  have hlo : 11/16 ≤ avg f := by linarith only [h₂,hnear]
  have hhi : avg f ≤ 13/16 := by linarith only [h₁,hnear]
  have hpos := C.positive hsmall (avg f) (.inl ⟨by linarith, by linarith⟩)
  have hup := Y_le_profile hρ hρ' C.poles hf hpos hh
  have hguard := C.or_line hsmall _ hlo hhi
  have hann := C.annulus hsmall f hf hm hs hd hnear.le
  have he := C.regime
  rw [Regime,hsmall,if_pos rfl] at he
  have hor := or_score_lower hρ hρ' he.2.1 (n+5)
  have hsqrt : (176776:ℝ)/1000000 ≤ Real.sqrt 2 / 8 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8), Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith only [hup,hguard,hann,hor,hsqrt]

theorem children (hρ : 0 < ρ) (hρ' : ρ < 1) (C : Checks ρ)
    (f : Cube (n+1) → ℝ) (hn : 6 < n+1) (hf : Boolean f) (hm : Monotone f)
    (hs : Shifted f) (hc : Eligible C.small f)
    (hh : payment ρ C.P f ≤ s ρ * C.P.B (avg f)) :
    Eligible C.small (upper f) ∧ Eligible C.small (lower f) ∧ Extra C.small (avg f) (width f) := by
  obtain ⟨r,rfl⟩ : ∃ r, n = r+6 :=
    ⟨n-6,(Nat.sub_add_cancel (Nat.lt_succ_iff.mp hn)).symm⟩
  change (C.small = true → 1/80 ≤ dist f (topOR (r+5))) at hc
  change (C.small = true → 1/80 ≤ dist (upper f) (topOR (r+4))) ∧
    (C.small = true → 1/80 ≤ dist (lower f) (topOR (r+4))) ∧ _
  have hclose (ht : C.small = true) :=
    eligible_children (n := r) hf hm hs (outside hρ hρ' C ht hf hm hs (hc ht) hh)
  refine ⟨fun ht => (hclose ht).1, fun ht => (hclose ht).2, ?_⟩
  intro ht
  exact C.radial ht f hf hm hs (radial_input hρ hρ' C ht hf hh) rfl

/-- Assemble all structural fields of the induction certificate. -/
def certificate (hρ : 0 < ρ) (hρ' : ρ < 1) (C : Checks ρ) : Certificate ρ where
  P := C.P
  small := C.small
  regime := C.regime
  Eligible := Eligible C.small
  compress := by
    intro n f hf hb
    obtain ⟨g,hg,hbg,hm,hs,hle,he⟩ := Shift.compress_shifted hρ hρ' hf hb
    exact ⟨g,hg,hbg,hm,hs,eligible_balanced hbg C.small,hle,he⟩
  center₁ := C.center₁
  center₂ := C.center₂
  surplus := C.surplus
  affine := affine_of_ends C.left C.right
  concave := C.concave
  base := fun _ hn hf hm hs hc hd => base_of_six C.base hn hf hm hs hc hd
  children := fun f hn hf hm hs hc _ hh => children hρ hρ' C f hn hf hm hs hc hh
  feasible := C.feasible

theorem stability (hρ : 0 < ρ) (hρ' : ρ < 1) (C : Checks ρ)
    {f : Cube n → ℝ} (hf : Boolean f) (hb : Balanced f) :
    benchmark ρ ≤ half ρ f ∧ (half ρ f = benchmark ρ ↔ Dictator f) :=
  theorem8 hρ hρ' (certificate hρ hρ' C) hf hb

end Checks

end NoiseStability.Bridge
end
end


/- Module EndRanges -/
section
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
end
end


/- Module FullRadius -/
section
/-!
# A rational profile for the full radius in Proposition 1

The small threshold on σ permits a single explicit profile. We use
`B(t) = t(1-t)(1.61 - .75 t(1-t) + .91/(1+20t))`.  A tangent minorant
for the square of the midpoint deficit reduces the scalar comparison
to a cubic in `v = x²`. The cubic is concave on `[0,m²]`, so its two
endpoint tests suffice. The three sign checks below are exact polynomial
identities with sums of squares and nonnegative remainders.
-/

noncomputable section

namespace NoiseStability.FullRadius

open NoiseStability.Removal NoiseStability.Pair

/-- Profile divided by the mean. -/
def R (t : ℝ) : ℝ :=
  (1 - t) * (161/100 - 3/4 * t * (1-t) + (91/100) / (1+20*t))

def B (t : ℝ) : ℝ := t * R t

private lemma ratio_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    R t ≤ R s := by
  have ht0 := hs.trans hst
  have h₁ : (1-t) * ((91/100) / (1 + 20*t)) ≤ (1-s) * ((91/100) / (1 + 20*s)) := by
    refine mul_le_mul (by linarith only [hst]) ?_ (by positivity) (by linarith only [hst, ht])
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hst])
  have h₂ : -2 ≤ (1-s)^2 + t * (s+t-2) := by
    linarith only [sq_nonneg (1-s), mul_nonneg ht0 (add_nonneg hs ht0), ht]
  unfold R
  linarith only [h₁, mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hst), hst]

theorem ratio_gt_two {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/25) : 2 < R t :=
  lt_of_lt_of_le (by norm_num [R]) (ratio_le ht ht' (by norm_num))

private lemma lower (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : t * (1-t) ≤ B t := by
  unfold B R
  apply mul_le_mul_of_nonneg_left _ ht
  apply le_mul_of_one_le_right (sub_nonneg.mpr ht')
  linarith only [sq_nonneg (2*t-1), show 0 ≤ (91/100) / (1+20*t) by positivity]

private lemma slope {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    B v - B u ≤ (63/25) * (v-u) := by
  have hh := ratio_le hu huv hv
  have h := ratio_le (s := 0) le_rfl (hu.trans huv) hv
  rw [show R 0 = 63/25 by norm_num [R]] at h
  unfold B
  linarith only [mul_le_mul_of_nonneg_left hh hu,
    mul_le_mul_of_nonneg_right h (sub_nonneg.mpr huv)]

/-! ## Algebra of the divided differences -/

private def w (m : ℝ) := 1 + 20 * m
private def u (m v : ℝ) := w m ^ 2 - 400 * v
private def q (m : ℝ) := 3 * (1 - m)
private def h (m : ℝ) := 59/25 - 9/2 * m * (1-m)

private def num (m : ℝ) :=
  m * (1-m) * ((161/100 - 3/4 * m * (1-m)) * w m + 91/100)

private def J (m v : ℝ) := (h m + 3/4 * v) * u m v * w m + 1911/100

private def F (m v : ℝ) :=
  (197/200 - 499/500 * q m ^ 2 * v) * u m v * w m ^ 2 +
  (2 * (499/500) * q m * v * w m - 2 * num m) * J m v

/-- Opposite of the quadratic coefficient in the cubic F. -/
private def K (m : ℝ) :=
  -(400 * (499/500) * q m ^ 2 * w m ^ 2 +
    2 * (499/500) * q m * w m ^ 2 * (3/4 * w m ^ 2 - 400 * h m) +
    600 * num m * w m)

private lemma num_eq {m : ℝ} (hm : 0 ≤ m) : B m * w m = num m := by
  have hw : 0 < 1 + 20*m := by positivity
  unfold B R num w
  field_simp [hw.ne']
  ring

set_option maxHeartbeats 1500000 in
private lemma midpoint {m x : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) (hl : x ≤ m) :
    (B m - (B (m+x) + B (m-x))/2) * u m (x^2) * w m = x^2 * J m (x^2) := by
  have h₀ : 0 < 1 + 20*m := by positivity
  have h₁ : 0 < 1 + 20*(m+x) := by positivity
  have h₂ : 0 < 1 + 20*(m-x) := by linarith only [hl]
  have he : u m (x^2) = (1+20*(m+x)) * (1+20*(m-x)) := by unfold u w; ring
  unfold J
  rw [he]
  unfold B R h w
  field_simp [h₀.ne', h₁.ne', h₂.ne']
  ring

/-! ## Exact sign certificates for three polynomials -/

set_option maxHeartbeats 1200000 in
private lemma at_zero {m : ℝ} (hm : 0 ≤ m) : 0 ≤ F m 0 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 500000000 by norm_num)
  rw [mul_zero]
  calc
    0 ≤ (100000*m^2 + 20057*m + 957) *
        ((73484*m^4 - 110250*m^3 + 24263*m^2 + 4587*m - 580)^2 +
        (-(122236*m^3) + 120078*m^2 - 25033*m + 416)^2) +
        (10174400000*m^10 + 16440679408*m^9 + 61643023008*m^8 +
        72790407540*m^7 + 65051363240*m^6 + 44317244027*m^5 +
        13612946293*m^4 + 7331114248*m^3 + 378216814*m^2 + 101436840*m + 4950608) := by
      positivity
    _ = _ := by
      unfold F J num u h q w
      ring

set_option maxHeartbeats 1500000 in
private lemma at_end {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) : 0 ≤ F m (m^2) := by
  have h₁ : 0 ≤ 107722 - 100000*m := by linarith only [hm']
  have h₂ : 0 ≤ 476448 - 100000*m := by linarith only [hm']
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 25000000000000000000 by norm_num)
  rw [mul_zero]
  calc
    0 ≤ (107722 - 100000*m) * (476448 - 100000*m) * (100000*m + 7154) *
        ((56124*m^3 - 26781*m^2 + 538*m + 107)^2 +
        (-(28861*m^2) + 6347*m - 235)^2) +
        (96624000000000000000*m^9 + 510152060160000000000*m^8 +
        824395825196422400000*m^7 + 1109533360985583307776*m^6 +
        900619648319629434112*m^5 + 294420066401175993856*m^4 +
        147669455565600231296*m^3 + 40389273814353140864*m^2 +
        3479068820851310592*m + 144213700610401024) := by
      positivity
    _ = _ := by
      unfold F J num u h q w
      ring

set_option maxHeartbeats 800000 in
private lemma concave {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) : 0 ≤ K m := by
  have h₁ : 0 ≤ 19644 - 1000*m := by linarith only [hm']
  have h₂ := sub_nonneg.mpr hm'
  have hw : 0 ≤ w m := by unfold w; positivity
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1000000000 by norm_num)
  rw [mul_zero]
  calc
    0 ≤ w m * (1-m) * ((19644 - 1000*m) * (1000*m + 50) *
        ((3027*m - 1386)^2 + 378^2) + (162729000000*m^4 + 264643974000*m^3 +
          281644912200*m^2 + 32202256800*m + 28238064000)) := by positivity
    _ = _ := by
      unfold K num h q w
      ring

set_option maxHeartbeats 1200000 in
private lemma cubic {m v : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ m^2) : 0 ≤ F m v := by
  rcases (sq_nonneg m).eq_or_lt with he | hp
  · have hh : v = 0 := le_antisymm (hv'.trans he.ge) hv
    rw [hh]
    exact at_zero hm
  apply le_of_mul_le_mul_left _ hp
  rw [mul_zero]
  have h₀ := at_zero hm
  have h₁ := at_end hm hm'
  have h₂ := concave hm hm'
  have hq : 0 ≤ q m := by unfold q; linarith only [hm']
  have hvv := sub_nonneg.mpr hv'
  calc
    0 ≤ (m^2-v) * F m 0 + v * F m (m^2) +
        m^2*v*(m^2-v)*(K m + 600*(499/500)*q m*w m^2*(m^2+v)) := by positivity
    _ = _ := by
      unfold K F J u
      ring

/-! ## Comparison and the strict result -/

set_option maxHeartbeats 1000000 in
private lemma deficit {σ m x : ℝ} (hσ' : σ ≤ 1/800)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hx : 0 ≤ x) (hl : x ≤ m) :
    B m ^ 2 + σ * (B m - (B (m+x) + B (m-x))/2)^2 ≤
      ((B (m+x) + B (m-x))/2)^2 + (197/200) * x^2 := by
  let A := (B (m+x) + B (m-x))/2
  let v := x^2
  have hv : 0 ≤ v := sq_nonneg x
  have hv' : v ≤ m^2 := by dsimp only [v]; nlinarith only [hx, hl]
  have hu : 0 < u m v := by unfold u w; linarith only [hm, hv']
  have hw : 0 < w m := by unfold w; positivity
  have hd : (B m-A) * u m v * w m = v * J m v := midpoint hm hx hl
  have hprod : v * F m v = ((197/200 - 499/500 * q m ^ 2 * v)*v +
      (2*(499/500)*q m*v - 2*B m)*(B m-A))*u m v*w m^2 := by
    unfold F
    rw [← num_eq hm]
    calc
      _ = (197/200 - 499/500*q m^2*v)*v*u m v*w m^2 +
          (2*(499/500)*q m*v - 2*B m)*w m*(v * J m v) := by ring
      _ = _ := by rw [← hd]; ring
  have htest := mul_nonneg hv (cubic hm hm' hv hv')
  rw [hprod] at htest
  have ht := nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left htest (sq_pos_of_pos hw)) hu
  change B m ^ 2 + σ * (B m - A)^2 ≤ A^2 + (197/200)*v
  linarith only [ht, sq_nonneg (B m - A - q m*v),
    mul_nonneg (show 0 ≤ 1 - σ - 499/500 by linarith only [hσ']) (sq_nonneg (B m - A))]

private lemma comparison {σ m x : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 1/800)
    (hx : 0 ≤ x) (hl : x ≤ m) (hr : x ≤ 1 - m) :
    B m ^ 2 + σ * (B m - (B (m+x) + B (m-x))/2)^2 ≤
      ((B (m+x) + B (m-x))/2)^2 + (x - σ*(B (m+x) - B (m-x)))^2 := by
  have hslope := slope (sub_nonneg.mpr hl) (show m-x ≤ m+x by linarith only [hx])
    (show m+x ≤ 1 by linarith only [hr])
  have hgap : (993/1000) * x ≤ x - σ * (B (m+x) - B (m-x)) := by
    linarith only [mul_le_mul_of_nonneg_left hslope hσ, mul_le_mul_of_nonneg_right hσ' hx, hx]
  have hsq := mul_self_le_mul_self (show 0 ≤ (993/1000)*x by positivity) hgap
  have hh := deficit hσ' (hx.trans hl) (by linarith only [hr, hx]) hx hl
  linarith only [hh, hsq, sq_nonneg x]

theorem profile {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 1/800) : Refined σ B where
  zero := by norm_num [B]
  one := by norm_num [B, R]
  center := by norm_num [B, R]
  lower := lower
  comparison := fun _ _ hx hl hr => comparison hσ hσ' hx hl hr

/-- Proposition 1 at the full stated disagreement radius. -/
theorem near_dictator_full {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hs : Real.sqrt (1 - ρ ^ 2) ≤ 1 / 400)
    {f : Cube n → ℝ} (hf : Boolean f) (hb : Balanced f) (i : Fin n) (b : Bool)
    (hd : 0 < disagreement f (coordinate i b))
    (hd' : disagreement f (coordinate i b) ≤ 1 / 25) :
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
  refine near_dictator_rho (cap := 1 / 25) hρ hρ' hs (profile hσ.le hσ') ?_ hf hb i b hd hd'
  intro t ht ht'
  rw [mul_comm 2 t]
  exact mul_lt_mul_of_pos_left (ratio_gt_two ht.le ht') ht

end NoiseStability.FullRadius
end
end


/- Module RemovalLimit -/
section
/-!
# A boundary bound from a removal profile at vanishing noise

The estimate is valid in every dimension and at every mean. The profile
only needs to work in some fixed right neighborhood of zero noise.
-/
noncomputable section
namespace NoiseStability.Removal
open Filter Topology Pair

theorem boundary_refined {n : ℕ} {f : Cube n → ℝ} (hf : Boolean f)
    {B : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hB : ∀ {σ : ℝ}, 0 ≤ σ → σ ≤ r → Refined σ B) :
    B (1-avg f) ≤ boundary (1/2) f := by
  let e : Cube n → ℝ := fun x => 1 - f x
  have be : Boolean e := by
    intro x
    rcases hf x with h|h <;> simp [e,h]
  have me : avg e = 1-avg f := by unfold e; rw [avg_sub, avg_const]
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hq := (tendsto_const_nhds (x := (1:ℝ))).sub hp
  have hs : Tendsto sigma (𝓝[>] 0) (𝓝 0) := by simpa [sigma] using (hp.mul hq).sqrt
  have ht : Tendsto (fun p : ℝ => Real.sqrt (1-p)*B (1-avg f)) (𝓝[>] 0) (𝓝 (B (1-avg f))) := by
    simpa using hq.sqrt.mul_const (B (1-avg f))
  have hv : Tendsto (fun p : ℝ => (half (1-2*p) f-avg f)/Real.sqrt p)
      (𝓝[>] 0) (𝓝 (boundary (1/2) f)) := by
    simpa only [half, score, Real.sqrt_eq_rpow] using
      first_variation hf (α := 1/2) (by norm_num) (by norm_num)
  apply le_of_tendsto_of_tendsto ht hv
  filter_upwards [self_mem_nhdsWithin, hp.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    hs.eventually (gt_mem_nhds hr),
    hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 202/1000))] with p hp0 hp1 hsr hsm
  have h0 : 0 < p := hp0
  have h1 : p < 1 := hp1
  have hσ : 0 < sigma p := Real.sqrt_pos.mpr (mul_pos h0 (sub_pos.mpr h1))
  have hw := refined h0.le h1.le hσ (le_of_lt hsm) (hB hσ.le (le_of_lt hsr)) be
  rw [me] at hw
  simp only [e, noise_compl, sub_sub_cancel, avg_sub, avg_noise] at hw
  rw [le_div_iff₀ (Real.sqrt_pos.mpr h0)]
  calc
    _ = sigma p * B (1 - avg f) := by unfold sigma; rw [Real.sqrt_mul h0.le]; ring
    _ ≤ _ := hw

end NoiseStability.Removal
end
end


/- Module TinyProfile -/
section
/-!
# A profile for the small-disagreement margin in Corollary 3

For distances at most 1/100, we use
`B(t) = t(1-t)(1.61 - .75 t(1-t) + 1/(1+30t))`.  A tangent minorant
for the square of the midpoint deficit reduces the scalar comparison
to a cubic in `v = x²`. The cubic is concave on `[0,m²]`, so its two
endpoint tests suffice. The three sign checks below are exact polynomial
identities with sums of squares and nonnegative remainders.
-/

noncomputable section

namespace NoiseStability.TinyProfile

open NoiseStability.Removal NoiseStability.Pair

/-- Profile divided by the mean. -/
def R (t : ℝ) : ℝ :=
  (1 - t) * (161/100 - 3/4 * t * (1-t) + 1 / (1+30*t))

def B (t : ℝ) : ℝ := t * R t

private lemma ratio_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    R t ≤ R s := by
  have ht0 := hs.trans hst
  have h₁ : (1-t) * (1 / (1 + 30*t)) ≤ (1-s) * (1 / (1 + 30*s)) := by
    refine mul_le_mul (by linarith only [hst]) ?_ (by positivity) (by linarith only [hst, ht])
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hst])
  have h₂ : -2 ≤ (1-s)^2 + t * (s+t-2) := by
    linarith only [sq_nonneg (1-s), mul_nonneg ht0 (add_nonneg hs ht0), ht]
  unfold R
  linarith only [h₁, mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hst), hst]

/-- The margin required for a split at distance at most 1/100. -/
theorem margin {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/100) :
    2*t + 2*min (28/100*t) (12/100000) ≤ B t := by
  unfold B
  rcases le_total t (1/1000) with h | h
  · have hR : 256/100 ≤ R t :=
      le_trans (by norm_num [R]) (ratio_le ht h (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left hR ht, min_le_left (28/100*t) (12/100000)]
  · have hR : 224/100 ≤ R t :=
      le_trans (by norm_num [R]) (ratio_le ht ht' (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left hR ht, min_le_right (28/100*t) (12/100000), h]

private lemma lower (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : t * (1-t) ≤ B t := by
  unfold B R
  apply mul_le_mul_of_nonneg_left _ ht
  apply le_mul_of_one_le_right (sub_nonneg.mpr ht')
  linarith only [sq_nonneg (2*t-1), show 0 ≤ 1 / (1+30*t) by positivity]

private lemma slope {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    B v - B u ≤ (261/100) * (v-u) := by
  have hh := ratio_le hu huv hv
  have h := ratio_le (s := 0) le_rfl (hu.trans huv) hv
  rw [show R 0 = 261/100 by norm_num [R]] at h
  unfold B
  linarith only [mul_le_mul_of_nonneg_left hh hu,
    mul_le_mul_of_nonneg_right h (sub_nonneg.mpr huv)]

/-! ## Algebra of the divided differences -/

private def w (m : ℝ) := 1 + 30 * m
private def u (m v : ℝ) := w m ^ 2 - 900 * v
private def q (m : ℝ) := 3 * (1 - m)
private def h (m : ℝ) := 59/25 - 9/2 * m * (1-m)

private def num (m : ℝ) :=
  m * (1-m) * ((161/100 - 3/4 * m * (1-m)) * w m + 1)

private def J (m v : ℝ) := (h m + 3/4 * v) * u m v * w m + 31

private def F (m v : ℝ) :=
  (197/200 - 499/500 * q m ^ 2 * v) * u m v * w m ^ 2 +
  (2 * (499/500) * q m * v * w m - 2 * num m) * J m v

/-- Opposite of the quadratic coefficient in the cubic F. -/
private def K (m : ℝ) :=
  -(900 * (499/500) * q m ^ 2 * w m ^ 2 +
    2 * (499/500) * q m * w m ^ 2 * (3/4 * w m ^ 2 - 900 * h m) +
    1350 * num m * w m)

private lemma num_eq {m : ℝ} (hm : 0 ≤ m) : B m * w m = num m := by
  have hw : 0 < 1 + 30*m := by positivity
  unfold B R num w
  field_simp [hw.ne']
  ring

set_option maxHeartbeats 1500000 in
private lemma midpoint {m x : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) (hl : x ≤ m) :
    (B m - (B (m+x) + B (m-x))/2) * u m (x^2) * w m = x^2 * J m (x^2) := by
  have h₀ : 0 < 1 + 30*m := by positivity
  have h₁ : 0 < 1 + 30*(m+x) := by positivity
  have h₂ : 0 < 1 + 30*(m-x) := by linarith only [hl]
  have he : u m (x^2) = (1+30*(m+x)) * (1+30*(m-x)) := by unfold u w; ring
  unfold J
  rw [he]
  unfold B R h w
  field_simp [h₀.ne', h₁.ne', h₂.ne']
  ring

/-! ## Exact sign certificates for three polynomials -/

set_option maxHeartbeats 1200000 in
private lemma at_zero {m : ℝ} (hm : 0 ≤ m) : 0 ≤ F m 0 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 5000000000 by norm_num)
  rw [mul_zero]
  calc
    0 ≤ (1000000*m^2 + 140508*m + 4683) *
        ((165340*m^4 - 248606*m^3 + 36099*m^2 + 22147*m - 908)^2 +
        (-(286288*m^3) + 284513*m^2 - 56074*m + 453)^2) +
        (184400000000*m^10 + 420539675200*m^9 + 1276530541840*m^8 + 1072169644640*m^7 +
        1684464811628*m^6 + 673745104508*m^5 + 475251497830*m^4 + 66085651618*m^3 +
        14648976011*m^2 + 1882713384*m + 103041341) := by positivity
    _ = _ := by
      unfold F J num u h q w
      ring

set_option maxHeartbeats 1500000 in
private lemma at_end {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) : 0 ≤ F m (m^2) := by
  have h₁ : 0 ≤ 10774 - 10000*m := by linarith only [hm']
  have h₂ : 0 ≤ 47648 - 10000*m := by linarith only [hm']
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 25000000000000000 by norm_num)
  rw [mul_zero]
  calc
    0 ≤ (10774 - 10000*m) * (47648 - 10000*m) * (10000*m + 495) *
        ((103107*m^3 - 50174*m^2 - 852*m + 164)^2 +
        (-(57673*m^2) + 13445*m - 263)^2) +
        (196551000000000000*m^9 + 72050022300000000*m^8 + 364791313367620000*m^7 +
        1607070490068370240*m^6 + 547859032654564640*m^5 + 568830993662043520*m^4 +
        64790857526314720*m^3 + 14550895700444800*m^2 + 4260244518494240*m +
        213636745374400) := by positivity
    _ = _ := by
      unfold F J num u h q w
      ring

set_option maxHeartbeats 800000 in
private lemma concave {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) : 0 ≤ K m := by
  have h₁ : 0 ≤ 199335 - 10000*m := by linarith only [hm']
  have h₂ := sub_nonneg.mpr hm'
  have hw : 0 ≤ w m := by unfold w; positivity
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 100000000000 by norm_num)
  rw [mul_zero]
  calc
    0 ≤ w m * (1-m) * ((199335 - 10000*m) * (10000*m + 336) *
        ((5526*m - 2505)^2 + 794^2) + (16167600000000*m^4 + 28544126760000*m^3 +
          29215135085440*m^2 + 7072142115600*m + 518077005840)) := by positivity
    _ = _ := by
      unfold K num h q w
      ring

set_option maxHeartbeats 1200000 in
private lemma cubic {m v : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ m^2) : 0 ≤ F m v := by
  rcases (sq_nonneg m).eq_or_lt with he | hp
  · have hh : v = 0 := le_antisymm (hv'.trans he.ge) hv
    rw [hh]
    exact at_zero hm
  apply le_of_mul_le_mul_left _ hp
  rw [mul_zero]
  have h₀ := at_zero hm
  have h₁ := at_end hm hm'
  have h₂ := concave hm hm'
  have hq : 0 ≤ q m := by unfold q; linarith only [hm']
  have hvv := sub_nonneg.mpr hv'
  calc
    0 ≤ (m^2-v) * F m 0 + v * F m (m^2) +
        m^2*v*(m^2-v)*(K m + 1350*(499/500)*q m*w m^2*(m^2+v)) := by positivity
    _ = _ := by
      unfold K F J u
      ring

/-! ## The refined profile comparison -/

set_option maxHeartbeats 1000000 in
private lemma deficit {σ m x : ℝ} (hσ' : σ ≤ 1/800)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hx : 0 ≤ x) (hl : x ≤ m) :
    B m ^ 2 + σ * (B m - (B (m+x) + B (m-x))/2)^2 ≤
      ((B (m+x) + B (m-x))/2)^2 + (197/200) * x^2 := by
  let A := (B (m+x) + B (m-x))/2
  let v := x^2
  have hv : 0 ≤ v := sq_nonneg x
  have hv' : v ≤ m^2 := by dsimp only [v]; nlinarith only [hx, hl]
  have hu : 0 < u m v := by unfold u w; linarith only [hm, hv']
  have hw : 0 < w m := by unfold w; positivity
  have hd : (B m-A) * u m v * w m = v * J m v := midpoint hm hx hl
  have hprod : v * F m v = ((197/200 - 499/500 * q m ^ 2 * v)*v +
      (2*(499/500)*q m*v - 2*B m)*(B m-A))*u m v*w m^2 := by
    unfold F
    rw [← num_eq hm]
    calc
      _ = (197/200 - 499/500*q m^2*v)*v*u m v*w m^2 +
          (2*(499/500)*q m*v - 2*B m)*w m*(v * J m v) := by ring
      _ = _ := by rw [← hd]; ring
  have htest := mul_nonneg hv (cubic hm hm' hv hv')
  rw [hprod] at htest
  have ht := nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left htest (sq_pos_of_pos hw)) hu
  change B m ^ 2 + σ * (B m - A)^2 ≤ A^2 + (197/200)*v
  linarith only [ht, sq_nonneg (B m - A - q m*v),
    mul_nonneg (show 0 ≤ 1 - σ - 499/500 by linarith only [hσ']) (sq_nonneg (B m - A))]

private lemma comparison {σ m x : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 1/800)
    (hx : 0 ≤ x) (hl : x ≤ m) (hr : x ≤ 1 - m) :
    B m ^ 2 + σ * (B m - (B (m+x) + B (m-x))/2)^2 ≤
      ((B (m+x) + B (m-x))/2)^2 + (x - σ*(B (m+x) - B (m-x)))^2 := by
  have hslope := slope (sub_nonneg.mpr hl) (show m-x ≤ m+x by linarith only [hx])
    (show m+x ≤ 1 by linarith only [hr])
  have hgap : (993/1000) * x ≤ x - σ * (B (m+x) - B (m-x)) := by
    linarith only [mul_le_mul_of_nonneg_left hslope hσ, mul_le_mul_of_nonneg_right hσ' hx, hx]
  have hsq := mul_self_le_mul_self (show 0 ≤ (993/1000)*x by positivity) hgap
  have hh := deficit hσ' (hx.trans hl) (by linarith only [hr, hx]) hx hl
  linarith only [hh, hsq, sq_nonneg x]

theorem profile {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 1/800) : Refined σ B where
  zero := by norm_num [B]
  one := by norm_num [B, R]
  center := by norm_num [B, R]
  lower := lower
  comparison := fun _ _ hx hl hr => comparison hσ hσ' hx hl hr

end NoiseStability.TinyProfile
end
end


/- Module UpperTail -/
section
/-!
# The upper-tail removal profile

Lemma 3 of Section 6.2. The only extra hypothesis on a finite nonnegative
family of weights and parameters is the one-dimensional test in the paper.
The proof bounds both divided differences without ever dividing by the
half-difference of the section means.
-/

noncomputable section

namespace NoiseStability.UpperTail

open NoiseStability.Pair NoiseStability.Removal

variable {ι : Type*} [Fintype ι] {n : ℕ}

def atom (k t : ℝ) := t * (1 - t) / (1 + k * t)
def ratio (k t : ℝ) := (1 - t) / (1 + k * t)
def curve (k t : ℝ) := (1 + k) / ((1 + k*t) * (1 + 2*k*t))
def slope (k t : ℝ) := (1 - 2*t) / (1 + 2*k*t)

def B (c k : ι → ℝ) (m : ℝ) := ∑ i, c i * atom (k i) m
def R (c k : ι → ℝ) (m : ℝ) := ∑ i, c i * ratio (k i) m
def A₀ (c k : ι → ℝ) (m : ℝ) := ∑ i, c i * (m * curve (k i) m)
def J (c k : ι → ℝ) (m : ℝ) := ∑ i, c i * slope (k i) m

/-- The scalar hypothesis in Lemma 3. -/
def Test (σ : ℝ) (c k : ι → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 →
    Real.sqrt (2 * R c k t * A₀ c k t) + 2 * σ * J c k t ≤ 1

theorem B_eq (c k : ι → ℝ) (t : ℝ) : B c k t = t * R c k t := by
  unfold B R
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold atom ratio
  ring

private lemma denominators {k m x t : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x)
    (hl : x ≤ m) (ht : t ≤ m) :
    1 + 2*k*t ≤ (1 + k*(m+x)) * (1 + k*(m-x)) := by
  linarith only [mul_nonneg hk (sub_nonneg.mpr ht),
    mul_nonneg (sq_nonneg k) (mul_nonneg (add_nonneg (hx.trans hl) hx) (sub_nonneg.mpr hl))]

private lemma atom_le {k m t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hle : t ≤ m) (he : m*(1-m) = t*(1-t)) : atom k m ≤ t * ratio k t := by
  unfold atom ratio
  rw [he, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg ht (by linarith only [ht']))
    (by positivity) (by linarith only [mul_le_mul_of_nonneg_left hle hk])

set_option maxHeartbeats 800000 in
private lemma atom_gap {k m x t : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x)
    (hl : x ≤ m) (ht : 0 ≤ t) (hle : t ≤ m) :
    atom k m - (atom k (m+x) + atom k (m-x))/2 ≤ x^2 * curve k t := by
  have hm := hx.trans hl
  have h₀ : 0 < 1 + k*m := by positivity
  have h₁ : 0 < 1 + k*(m+x) := by positivity
  have h₂ : 0 < 1 + k*(m-x) := by
    have hn := sub_nonneg.mpr hl
    positivity
  calc
    _ = x^2 * ((1+k) / ((1+k*m) * ((1+k*(m+x)) * (1+k*(m-x))))) := by
      unfold atom
      field_simp [h₀.ne', h₁.ne', h₂.ne']
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      unfold curve
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul (by linarith only [mul_le_mul_of_nonneg_left hle hk])
        (denominators hk hx hl hle) (by positivity) h₀.le

set_option maxHeartbeats 600000 in
private lemma atom_slope {k m x t : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x)
    (hl : x ≤ m) (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hle : t ≤ m) :
    atom k (m+x) - atom k (m-x) ≤ 2*x*slope k t := by
  have hm := hx.trans hl
  have h₁ : 0 < 1 + k*(m+x) := by positivity
  have h₂ : 0 < 1 + k*(m-x) := by
    have hn := sub_nonneg.mpr hl
    positivity
  calc
    _ = 2*x * ((1-2*m-k*(m^2-x^2)) / ((1+k*(m+x)) * (1+k*(m-x)))) := by
      unfold atom
      field_simp [h₁.ne', h₂.ne']
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold slope
      have hnum : 1-2*m-k*(m^2-x^2) ≤ 1-2*t := by
        linarith only [hle, mul_nonneg hk (mul_nonneg (add_nonneg hm hx) (sub_nonneg.mpr hl))]
      exact (div_le_div_of_nonneg_right hnum (mul_pos h₁ h₂).le).trans
        (div_le_div_of_nonneg_left (by linarith only [ht']) (by positivity)
          (denominators hk hx hl hle))

variable {c k : ι → ℝ}

private lemma B_nonneg (hc : ∀ i, 0 ≤ c i) (hk : ∀ i, 0 ≤ k i)
    {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) : 0 ≤ B c k m := by
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (hc i)
  unfold atom
  have h := hk i
  have hn := sub_nonneg.mpr hm'
  positivity

private theorem gap_bound (hc : ∀ i, 0 ≤ c i) (hk : ∀ i, 0 ≤ k i)
    {m x t : ℝ} (hx : 0 ≤ x) (hl : x ≤ m) (hm' : m ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hle : t ≤ m) (he : m*(1-m) = t*(1-t)) :
    2 * B c k m * (B c k m - (B c k (m+x) + B c k (m-x))/2) ≤
      x^2 * (2 * R c k t * A₀ c k t) := by
  let C := ∑ i, c i * curve (k i) t
  have hC : 0 ≤ C := by
    apply Finset.sum_nonneg
    intro i _
    have hh := hk i
    apply mul_nonneg (hc i)
    unfold curve
    positivity
  have hA : A₀ c k t = t * C := by
    unfold A₀ C
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h₁ : B c k m ≤ t * R c k t := by
    unfold B R
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact (mul_le_mul_of_nonneg_left (atom_le (hk i) ht ht' hle he) (hc i)).trans_eq
      (by ring)
  have h₂ : B c k m - (B c k (m+x) + B c k (m-x))/2 ≤ x^2 * C := by
    unfold B C
    rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left (atom_gap (hk i) hx hl ht hle) (hc i)]
  have hB := B_nonneg hc hk (hx.trans hl) hm'
  calc
    _ ≤ 2 * B c k m * (x^2*C) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ ≤ 2 * (t*R c k t) * (x^2*C) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (by positivity)
    _ = _ := by rw [hA]; ring

private theorem slope_bound (hc : ∀ i, 0 ≤ c i) (hk : ∀ i, 0 ≤ k i)
    {m x t : ℝ} (hx : 0 ≤ x) (hl : x ≤ m)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hle : t ≤ m) :
    B c k (m+x) - B c k (m-x) ≤ 2*x*J c k t := by
  unfold B J
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (atom_slope (hk i) hx hl ht ht' hle) (hc i)]

theorem comparison {σ : ℝ} (hσ : 0 ≤ σ)
    (hc : ∀ i, 0 ≤ c i) (hk : ∀ i, 0 ≤ k i) (h : Test σ c k)
    {m x : ℝ} (hx : 0 ≤ x) (hl : x ≤ m) (hr : x ≤ 1-m) :
    2 * B c k m * (B c k m - (B c k (m+x) + B c k (m-x))/2) ≤
      (x - σ * (B c k (m+x) - B c k (m-x)))^2 := by
  let t := min m (1-m)
  have ht : 0 ≤ t := le_min (hx.trans hl) (hx.trans hr)
  have ht' : t ≤ 1/2 := by
    rcases le_total m (1-m) with hm | hm
    · exact (min_le_left _ _).trans (by linarith only [hm])
    · exact (min_le_right _ _).trans (by linarith only [hm])
  have he : m*(1-m) = t*(1-t) := by
    unfold t
    rcases le_total m (1-m) with hm | hm
    · rw [min_eq_left hm]
    · rw [min_eq_right hm]; ring
  have hle : t ≤ m := min_le_left _ _
  have hg := gap_bound hc hk hx hl (by linarith only [hx, hr]) ht ht' hle he
  have hs := slope_bound hc hk hx hl ht ht' hle
  have htest := h t ht ht'
  have hne : 0 ≤ 2 * R c k t * A₀ c k t := by
    have hR : 0 ≤ R c k t := by
      apply Finset.sum_nonneg
      intro i _
      have hh := hk i
      have ht1 : 0 ≤ 1-t := by linarith only [ht']
      apply mul_nonneg (hc i)
      unfold ratio
      positivity
    have hA : 0 ≤ A₀ c k t := by
      apply Finset.sum_nonneg
      intro i _
      have hh := hk i
      apply mul_nonneg (hc i)
      unfold curve
      positivity
    positivity
  have hh : x * Real.sqrt (2 * R c k t * A₀ c k t) ≤
      x - σ * (B c k (m+x) - B c k (m-x)) := by
    linarith only [mul_le_mul_of_nonneg_left htest hx, mul_le_mul_of_nonneg_left hs hσ]
  have hsq := pow_le_pow_left₀ (show 0 ≤ x * Real.sqrt (2 * R c k t * A₀ c k t) by positivity) hh 2
  rw [mul_pow, Real.sq_sqrt hne] at hsq
  exact hg.trans hsq

/-! ## Induction on the cube -/

private theorem step {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hσ : 0 < sigma p) (hσ' : sigma p ≤ 34/100)
    (hc : ∀ i, 0 ≤ c i) (hk : ∀ i, 0 ≤ k i) (h : Test (sigma p) c k)
    {f : Cube (n+1) → ℝ} (hf : Boolean f) (b : Bool)
    (hord : avg (slice f (!b)) ≤ avg (slice f b))
    (ih : ∀ g : Cube n → ℝ, Boolean g → B c k (avg g) ≤ Y p g) :
    B c k (avg f) ≤ Y p f := by
  let g := slice f b
  let l := slice f (!b)
  let x := (avg g - avg l) / 2
  let m := avg f
  have hg : Boolean g := boolean_slice hf b
  have hl : Boolean l := boolean_slice hf (!b)
  have hmean : m = (avg g + avg l) / 2 := by
    dsimp only [m, g, l]
    cases b
    · exact mean_slice f
    · rw [mean_slice f]
      simp only [Bool.not_true]
      ring
  have hplus : m + x = avg g := by dsimp only [x]; linarith only [hmean]
  have hminus : m - x = avg l := by dsimp only [x]; linarith only [hmean]
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hord) (by norm_num)
  have hgu := mean_unit hg
  have hlu := mean_unit hl
  have hx₁ : x ≤ m := by linarith only [hminus, hlu.1]
  have hx₂ : x ≤ 1 - m := by linarith only [hplus, hgu.2]
  have ha := comparison hσ.le hc hk h hx hx₁ hx₂
  rw [hplus, hminus] at ha
  have hm := normalized_mix hp hp' hσ hf b
  refine upper_tail_step hσ.le hσ' (B_nonneg hc hk hgu.1 hgu.2)
    (B_nonneg hc hk hlu.1 hlu.2) (ih g hg) (ih l hl) hm.1 ?_ ha
  have hm' : ((Y p g + Y p l)/2)^2 + (x - sigma p * (Y p g - Y p l))^2 ≤
      Y p f ^ 2 + sigma p * (Y p f - (Y p g + Y p l)/2)^2 := hm.2
  linarith only [hm', mul_nonneg (show 0 ≤ 1 - sigma p by linarith only [hσ'])
    (sq_nonneg (Y p f - (Y p g + Y p l)/2))]

theorem normalized {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hσ : 0 < sigma p) (hσ' : sigma p ≤ 34/100)
    (hc : ∀ i, 0 ≤ c i) (hk : ∀ i, 0 ≤ k i) (h : Test (sigma p) c k)
    {f : Cube n → ℝ} (hf : Boolean f) : B c k (avg f) ≤ Y p f := by
  induction n with
  | zero =>
    let x : Cube 0 := fun _ => false
    have he : avg f = f x := by
      have hc' : f = fun _ => f x := funext (fun y => congrArg f (Subsingleton.elim y x))
      exact (congrArg avg hc').trans (avg_const _ _)
    have hb : B c k (avg f) = 0 := by
      rw [he]
      rcases hf x with hh | hh <;> simp [hh, B, atom]
    rw [hb]
    unfold Y avg
    refine div_nonneg (div_nonneg (Finset.sum_nonneg ?_) (card_pos 0).le) (by positivity)
    intro y _
    have hy := noise_mem (ρ := 1 - 2*p) (by linarith only [hp']) (by linarith only [hp]) hf.mem y
    exact H_nonneg hy.1 hy.2
  | succ j ih =>
    have ih' : ∀ g : Cube j → ℝ, Boolean g → B c k (avg g) ≤ Y p g :=
      fun g hg => by apply ih; exact hg
    rcases le_total (avg (slice f false)) (avg (slice f true)) with ho | ho
    · exact step hp hp' hσ hσ' hc hk h hf true ho ih'
    · exact step hp hp' hσ hσ' hc hk h hf false ho ih'

/-- Lemma 3. The scalar test implies the unscaled removal estimate for
every dimension, without hypotheses on monotonicity or balance. -/
theorem upper_tail {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hσ : 0 < sigma p) (hσ' : sigma p ≤ 34/100)
    (hc : ∀ i, 0 ≤ c i) (hk : ∀ i, 0 ≤ k i) (h : Test (sigma p) c k)
    {f : Cube n → ℝ} (hf : Boolean f) :
    sigma p * B c k (avg f) ≤ avg (fun x =>
      Real.sqrt (1 - noise (1 - 2 * p) f x) - (1 - noise (1 - 2 * p) f x)) := by
  have ht := mul_le_mul_of_nonneg_left (normalized hp hp' hσ hσ' hc hk h hf)
    (show 0 ≤ 2 * sigma p by positivity)
  rw [← avg_H hσ] at ht
  unfold H at ht
  rw [avg_mul] at ht
  linarith only [ht]

/-! ## The two medium profiles used in Section 4

The two zero entries in each of the original five-entry lists are omitted.
We index the three surviving entries and one zero by pairs of bits.
-/

private def triple (a b d : ℝ) (i : Bool × Bool) : ℝ :=
  if i.1 then (if i.2 then d else b) else (if i.2 then a else 0)

def params := triple 0 18 40
def first := triple (1120/1000) (222/1000) (109/1000)
def second := triple (1060/1000) (75/1000) (166/1000)

lemma params_nonneg (i : Bool × Bool) : 0 ≤ params i := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [params, triple]

lemma first_nonneg (i : Bool × Bool) : 0 ≤ first i := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [first, triple]

lemma second_nonneg (i : Bool × Bool) : 0 ≤ second i := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [second, triple]

private lemma test_of_square {σ s : ℝ} (hs : 0 ≤ s) (hσ : σ ≤ s)
    (hc : ∀ i, 0 ≤ c i) (hk : ∀ i, 0 ≤ k i) (hsum : 2*s*(∑ i, c i) ≤ 1)
    (hsq : ∀ t, 0 ≤ t → t ≤ 1/2 →
      0 ≤ (1 - 2*s*J c k t)^2 - 2*R c k t*A₀ c k t) : Test σ c k := by
  intro t ht ht'
  have hJ : 0 ≤ J c k t := by
    apply Finset.sum_nonneg
    intro i _
    have hi := hk i
    apply mul_nonneg (hc i)
    unfold slope
    exact div_nonneg (by linarith only [ht']) (by positivity)
  have hJ' : J c k t ≤ ∑ i, c i := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_of_le_one_right (hc i)
    have hi := hk i
    unfold slope
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [ht, mul_nonneg hi ht])
  have hu := (mul_le_mul_of_nonneg_left hJ' (show 0 ≤ 2*s by positivity)).trans hsum
  have hr := Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr hu, sub_nonneg.mp (hsq t ht ht')⟩
  linarith only [hr, mul_le_mul_of_nonneg_right hσ hJ]

set_option maxHeartbeats 3000000 in
theorem test_first {σ : ℝ} (hσ : σ ≤ 215/1000) : Test σ first params := by
  apply test_of_square (by norm_num) hσ first_nonneg params_nonneg
  · norm_num [first, triple, Fintype.sum_prod_type, Fintype.sum_bool]
  intro t ht _
  apply le_of_mul_le_mul_left _
    (show 0 < 10000000000*(1+18*t)^2*(1+36*t)^2*(1+40*t)^2*(1+80*t)^2 by positivity)
  rw [mul_zero]
  calc
    0 ≤ 147000000000000000*t^6*(1000*t^2-93*t-7)^2 + 170000000000*t^3*(1000*t-22)^2 +
        (765542051119104000000*t^10 + 104836779317329920000*t^9 +
        6487086498684518400*t^8 + 197295268634481438720*t^7 + 15724671632559101184*t^6 +
        8022577454140544*t^5 + 92613466124816*t^4 + 148283316314688*t^3 +
        16580401679144*t^2 + 271008182280*t + 1414286449) := by positivity
    _ = _ := by
      norm_num [J, R, A₀, first, params, triple, ratio, slope, curve,
        Fintype.sum_prod_type, Fintype.sum_bool]
      field_simp
      ring

set_option maxHeartbeats 3000000 in
theorem test_second {σ : ℝ} (hσ : σ ≤ 270/1000) : Test σ second params := by
  apply test_of_square (by norm_num) hσ second_nonneg params_nonneg
  · norm_num [second, triple, Fintype.sum_prod_type, Fintype.sum_bool]
  intro t ht _
  apply le_of_mul_le_mul_left _
    (show 0 < 2500000000*(1+18*t)^2*(1+36*t)^2*(1+40*t)^2*(1+80*t)^2 by positivity)
  rw [mul_zero]
  calc
    0 ≤ 38000000000000000*t^6*(1000*t^2-54*t-8)^2 + 1200000000*t^2*(1000*t-7)^2 +
        (244367645802496000000*t^10 + 14235422093475840000*t^9 +
        65506831442478694400*t^8 + 23104290924257771520*t^7 + 3955879290474737664*t^6 +
        198329499001305600*t^5 + 17861148196624*t^4 + 798143774752*t^3 +
        908470689616*t^2 + 31465762536*t + 221206129) := by positivity
    _ = _ := by
      norm_num [J, R, A₀, second, params, triple, ratio, slope, curve,
        Fintype.sum_prod_type, Fintype.sum_bool]
      field_simp
      ring


theorem ratio_decreasing (hc : ∀ i, 0 ≤ c i) (hk : ∀ i, 0 ≤ k i)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    R c k t ≤ R c k s := by
  have ht0 := hs.trans hst
  apply Finset.sum_le_sum
  intro i _
  have hi := hk i
  apply mul_le_mul_of_nonneg_left _ (hc i)
  unfold ratio
  exact (div_le_div_of_nonneg_right (show 1-t ≤ 1-s by linarith only [hst])
    (by positivity)).trans (div_le_div_of_nonneg_left (by linarith only [hst, ht])
      (by positivity) (by linarith only [mul_le_mul_of_nonneg_left hst hi]))

theorem first_endpoint : 127/100 < R first params (1/500) := by
  norm_num [R, first, params, ratio, triple, Fintype.sum_prod_type, Fintype.sum_bool]

theorem second_endpoint : 127/100 < R second params (1/500) := by
  norm_num [R, second, params, ratio, triple, Fintype.sum_prod_type, Fintype.sum_bool]

/-- Section 4, upper tail in interval J. The second profile in fact gives
the conclusion all the way to σ = 0.27. -/
theorem half_ge {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hσ : 0 < sigma p) (hσ' : sigma p ≤ 270/1000)
    {f : Cube n → ℝ} (hf : Boolean f) (hm : 998/1000 ≤ avg f) :
    avg f + 127/100 * sigma p * (1-avg f) ≤ half (1-2*p) f := by
  have hu : 0 ≤ 1 - avg f := sub_nonneg.mpr (mean_unit hf).2
  have hu' : 1 - avg f ≤ 1/500 := by linarith only [hm]
  have hR := second_endpoint.le.trans
    (ratio_decreasing second_nonneg params_nonneg hu hu' (by norm_num))
  have hg : Boolean (fun x => 1 - f x) := by
    intro x
    rcases hf x with hh | hh <;> simp [hh]
  have hz := upper_tail hp hp' hσ (by linarith only [hσ']) second_nonneg params_nonneg
    (test_second hσ') hg
  simp only [noise_compl, sub_sub_cancel] at hz
  rw [B_eq, avg_sub, avg_const, avg_sub, avg_noise] at hz
  unfold half score
  linarith only [hz, mul_le_mul_of_nonneg_left hR (mul_nonneg hσ.le hu)]

/-- The preceding estimate expressed in the paper's correlation variable. -/
theorem half_ge_rho {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hs : Real.sqrt (1 - ρ ^ 2) ≤ 54/100)
    {f : Cube n → ℝ} (hf : Boolean f) (hm : 998/1000 ≤ avg f) :
    avg f + 127/100 * (Real.sqrt (1-ρ^2)/2) * (1-avg f) ≤ half ρ f := by
  let p := (1-ρ)/2
  have hp : 0 < p := by unfold p; linarith only [hρ']
  have hp' : p < 1 := by unfold p; linarith only [hρ]
  have hσ : 0 < sigma p := Real.sqrt_pos.2 (mul_pos hp (sub_pos.mpr hp'))
  have he : 1 - ρ ^ 2 = (2 * sigma p) ^ 2 := by
    rw [mul_pow, show sigma p ^ 2 = p * (1-p) from
      Real.sq_sqrt (mul_nonneg hp.le (sub_nonneg.mpr hp'.le))]
    unfold p
    ring
  rw [he, Real.sqrt_sq (by positivity)] at hs ⊢
  have h := half_ge hp.le hp'.le hσ (by linarith only [hs]) hf hm
  rw [show 1 - 2*p = ρ by unfold p; ring] at h
  linarith only [h]

end NoiseStability.UpperTail
end
end


/- Module Range -/
section
/-!
# A sufficient range condition, with the two-bit case as an application

This is a direct proof of a special case of the main result. It does not
invoke any of the numerical profile estimates. The chord estimate is kept
quantitative so the second-moment theorem also gives rigidity.
-/
noncomputable section
namespace NoiseStability
variable {n : ℕ} {ρ : ℝ} {f : Cube n → ℝ}

lemma chord_deficit {p q t : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1)
    (hs : p+q = 1) (ht : p ≤ t) (ht' : t ≤ q) :
    t - p*q - t^2 ≤ 4 * ((Real.sqrt p + Real.sqrt q) * Real.sqrt t - t - Real.sqrt p * Real.sqrt q) := by
  have hn := hp.trans ht
  have hqn := hn.trans ht'
  have hz := Real.sqrt_nonneg t
  have ha := Real.sqrt_le_sqrt ht
  have hb := Real.sqrt_le_sqrt ht'
  have h1 : Real.sqrt q ≤ 1 := by simpa using Real.sqrt_le_sqrt hq
  have h2 : 0 ≤ (Real.sqrt t - Real.sqrt p) * (Real.sqrt q - Real.sqrt t) :=
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  have h3 : (Real.sqrt t + Real.sqrt p)*(Real.sqrt q + Real.sqrt t) ≤ 4 := by
    have k := mul_le_mul (show Real.sqrt t + Real.sqrt p ≤ 2 by linarith)
      (show Real.sqrt q + Real.sqrt t ≤ 2 by linarith)
      (show 0 ≤ Real.sqrt q + Real.sqrt t by positivity) (show (0:ℝ) ≤ 2 by norm_num)
    linarith
  calc
    _ = (t-p)*(q-t) := by linarith only [congrArg (fun v : ℝ => v*t) hs]
    _ = (Real.sqrt t - Real.sqrt p) * (Real.sqrt q - Real.sqrt t) *
        ((Real.sqrt t + Real.sqrt p)*(Real.sqrt q + Real.sqrt t)) := by
          calc
            _ = (Real.sqrt t ^ 2 - Real.sqrt p ^ 2)*(Real.sqrt q ^ 2 - Real.sqrt t ^ 2) := by
              rw [Real.sq_sqrt hn, Real.sq_sqrt hp, Real.sq_sqrt hqn]
            _ = _ := by ring
    _ ≤ (Real.sqrt t - Real.sqrt p) * (Real.sqrt q - Real.sqrt t) * 4 :=
      mul_le_mul_of_nonneg_left h3 h2
    _ = _ := by linarith only [Real.sq_sqrt hn]

def InBand (ρ : ℝ) (f : Cube n → ℝ) : Prop :=
  ∀ x, (1 - ρ)/2 ≤ noise ρ f x ∧ noise ρ f x ≤ (1 + ρ)/2

theorem band_gap (hρ' : ρ < 1) (hb : Balanced f) (hr : InBand ρ f) :
    (((1-ρ)/2)^2+((1+ρ)/2)^2)/2 - avg (fun x => (noise ρ f x)^2) ≤
    4 * (Real.sqrt ((1-ρ)/2) + Real.sqrt ((1+ρ)/2)) * (half ρ f - benchmark ρ) := by
  let p := (1-ρ)/2
  let q := (1+ρ)/2
  have hp : 0 ≤ p := by unfold p; linarith
  have hq : q ≤ 1 := by unfold q; linarith
  have hs : p + q = 1 := by unfold p q; ring
  have hqn : 0 ≤ q := by
    have hh := (hr (fun _ => false)).1.trans (hr (fun _ => false)).2
    exact hp.trans hh
  have h : avg (fun x => noise ρ f x - p*q - (noise ρ f x)^2) ≤
      avg (fun x => 4 * ((Real.sqrt p + Real.sqrt q) * Real.sqrt (noise ρ f x)
        - noise ρ f x - Real.sqrt p * Real.sqrt q)) :=
    avg_mono (fun x => chord_deficit hp hq hs (hr x).1 (hr x).2)
  unfold Balanced at hb
  rw [avg_sub, avg_sub, avg_const, avg_mul, avg_sub, avg_sub, avg_mul,
      avg_const, avg_noise, hb] at h
  change (p^2+q^2)/2 - _ ≤
    4 * (Real.sqrt p + Real.sqrt q) * (avg (fun x => Real.sqrt (noise ρ f x)) -
      (Real.sqrt p + Real.sqrt q)/2)
  linarith only [h, Real.sq_sqrt hp, Real.sq_sqrt hqn, hs,
    congrArg (fun z : ℝ => z ^ 2) hs]

theorem sharp_of_band (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hf : Boolean f) (hb : Balanced f) (hr : InBand ρ f) : SharpHalf ρ f := by
  by_cases hd : Dictator f
  · have he : half ρ f = benchmark ρ := score_dictator Real.sqrt ρ hd
    exact ⟨he.ge, fun _ => hd, fun _ => he⟩
  have h := lt_of_lt_of_le (sub_pos.mpr (second_moment_strict hρ hρ' hf hb hd))
    (band_gap hρ' hb hr)
  have h' : benchmark ρ < half ρ f :=
    sub_pos.mp (pos_of_mul_pos_right h (by positivity))
  exact ⟨h'.le, fun he => (h'.ne he.symm).elim, fun hd' => (hd hd').elim⟩

namespace Small
open Second

def star : Cube 0 := fun _ => false

theorem sum_zero (g : Cube 0 → ℝ) : ∑ x, g x = g star := by
  rw [Finset.sum_eq_single_of_mem star (Finset.mem_univ _)]
  intro x _ h
  exact (h (Subsingleton.elim x star)).elim

theorem avg_zero (g : Cube 0 → ℝ) : avg g = g star := by
  have h : g = fun _ => g star := funext fun i => congrArg g (Subsingleton.elim i star)
  exact (congrArg avg h).trans (avg_const _ _)

def node (a b : Bool) : Cube 2 := prepend a (prepend b star)

theorem avg_two (g : Cube 2 → ℝ) : avg g =
    (g (node false false) + g (node false true) +
     g (node true false) + g (node true true)) / 4 := by
  rw [avg_split, avg_split, avg_split, avg_zero, avg_zero, avg_zero, avg_zero]
  unfold node
  ring

theorem exhaust_two (x : Cube 2) : ∃ a b : Bool, x = node a b := by
  obtain ⟨⟨a, w⟩, he⟩ := (glue 1).surjective x
  obtain ⟨⟨b, z⟩, he'⟩ := (glue 0).surjective w
  have hz : z = star := Subsingleton.elim _ _
  subst z
  subst w
  exact ⟨a,b,he.symm⟩

/-- On a two-cube, all outputs other than the input and its antipode have
the same transition probability. Balance supplies their total mass. -/
theorem two_formula {g : Cube 2 → ℝ} (hb : Balanced g) (ρ : ℝ) (a b : Bool) :
    noise ρ g (node a b) = (1-ρ^2)/2 + ρ*((1+ρ)/2)*g (node a b) -
      ρ*((1-ρ)/2)*g (node (!a) (!b)) := by
  unfold Balanced at hb
  rw [avg_two] at hb
  have ht : g (node false false) + g (node false true) +
      g (node true false) + g (node true true) = 2 := by linarith
  have he := congrArg (fun t : ℝ => t * ((1-ρ^2)/4)) ht
  have hw : weight ρ star star = 1 := by simp [weight]
  unfold noise
  rw [sum_split, sum_split, sum_split, sum_zero, sum_zero, sum_zero, sum_zero]
  unfold node at *
  cases a <;> cases b <;>
    simp [weight_prepend, hw, bitWeight] <;> linarith only [he]

theorem two_band (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    {g : Cube 2 → ℝ} (hf : Boolean g) (hb : Balanced g) : InBand ρ g := by
  intro x
  obtain ⟨a,b,rfl⟩ := exhaust_two x
  rw [two_formula hb]
  have hc : 0 ≤ ρ*((1+ρ)/2) := by positivity
  have hd : 0 ≤ ρ*((1-ρ)/2) := mul_nonneg hρ (by linarith)
  have hu := hf.mem (node a b)
  have hv := hf.mem (node (!a) (!b))
  constructor
  · linarith only [mul_nonneg hc hu.1, mul_le_of_le_one_right hd hv.2]
  · linarith only [mul_le_of_le_one_right hc hu.2, mul_nonneg hd hv.1]

theorem one_dictator {g : Cube 1 → ℝ} (hf : Boolean g) (hb : Balanced g) :
    Dictator g := by
  unfold Balanced at hb
  rw [avg_split, avg_zero, avg_zero] at hb
  refine ⟨0, if g (prepend true star) = 1 then true else false, ?_⟩
  intro x
  obtain ⟨⟨a,z⟩,rfl⟩ := (glue 0).surjective x
  have hz : z = star := Subsingleton.elim _ _
  subst z
  change g (prepend a star) = if prepend a star 0 = _ then _ else _
  rw [prepend_zero]
  rcases hf (prepend true star) with h | h
  · have h' : g (prepend false star) = 1 := by linarith
    cases a <;> simp [h, h']
  · have h' : g (prepend false star) = 0 := by linarith
    cases a <;> simp [h, h']

end Small

theorem sharp_small (hn : n ≤ 2) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hf : Boolean f) (hb : Balanced f) : SharpHalf ρ f := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases h with rfl | rfl | rfl
  · unfold Balanced at hb
    rw [Small.avg_zero] at hb
    rcases hf Small.star with H | H <;> linarith
  · have hd := Small.one_dictator hf hb
    have he : half ρ f = benchmark ρ := score_dictator _ _ hd
    exact ⟨he.ge, fun _ => hd, fun _ => he⟩
  · exact sharp_of_band hρ hρ' hf hb (Small.two_band hρ.le hρ'.le hf hb)

theorem tsallis_small (hn : n ≤ 2) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hf : Boolean f) (hb : Balanced f) {α : ℝ} (ha : 1/2 ≤ α) (ha' : α ≤ 2) :
    TsallisConclusion α ρ f :=
  tsallis_of_half hρ hρ' hf hb (fun h h' => sharp_small hn h h' hf hb) ha ha'

end NoiseStability
end
end


/- Module SplineShape -/
section
/-!
# Explicit profiles in Section 11

The controls are interpolated before evaluating a cubic. On interior spans
we use the three de Boor stages. The center has the closed formula with
weights (1,4,1)/6. On each outermost span the two endpoint values suffice
since the input controls reproduce an affine function. These special
formulas are part of the definition. No general theorem identifying
different implementations of B-spline evaluation is assumed.

All shape properties below are for real arguments throughout each span.
-/

noncomputable section
namespace NoiseStability.Spline
open Certificates Set

set_option maxHeartbeats 1200000

/-- A simultaneous evaluation of any of the three columns. -/
abbrev Values := (Row → ℤ) → ℝ

def blend (x y : Values) (w : ℝ) : Values := fun a => lerp (x a) (y a) w

def control (s t : Table) (w : ℝ) (i : ℕ) : Values :=
  fun a => entry a (s.rows[i]?.getD default, t.rows[i]?.getD default) w

def interiorKnots : List ℕ :=
  [5,10,20,40,50,100,150,200,250,300,350,400,450,500,550,600,
    650,700,750,800,850,900,950,960,980,990,995]

def knot (i : ℕ) : ℝ :=
  ((([0,0,0,0] ++ interiorKnots ++ [1000,1000,1000,1000])[i]?.getD 1000 : ℕ) : ℝ)/1000

def spanIndex (m : ℝ) : ℕ :=
  min 27 (interiorKnots.takeWhile fun n => decide ((n:ℝ)/1000 ≤ m)).length

/-- Clamping ensures a convex interpolation even for an out-of-range input. -/
def fraction (m : ℝ) (i j : ℕ) : ℝ :=
  max 0 (min 1 ((m-knot i)/(knot j-knot i)))

def deBoor (c : ℕ → Values) (m : ℝ) : Values :=
  let j := spanIndex m
  let a := blend (c j) (c (j+1)) (fraction m (j+1) (j+4))
  let b := blend (c (j+1)) (c (j+2)) (fraction m (j+2) (j+5))
  let d := blend (c (j+2)) (c (j+3)) (fraction m (j+3) (j+6))
  let p := blend a b (fraction m (j+2) (j+4))
  let q := blend b d (fraction m (j+3) (j+5))
  blend p q (fraction m (j+3) (j+4))

def eval (c : ℕ → Values) (m : ℝ) : Values :=
  if m ≤ 1/200 then blend (c 0) (c 2) (200*m)
  else if 199/200 ≤ m then blend (c 30) (c 28) (200*(1-m))
  else if m = 1/2 then blend (blend (c 14) (c 16) (1/2)) (c 15) (2/3)
  else deBoor c m

def profiles (s t : Table) (w k h : ℝ) : Split.Profiles :=
  let f := eval (control s t w)
  ⟨fun m => f m Row.b, fun m => f m Row.a₁, fun m => f m Row.a₂, k,h⟩

/-- Pointwise convexity is all that is needed for the spline evaluation. -/
theorem eval_preserves {c : ℕ → Values} {P : Values → Prop}
    (hc : ∀ i, i < 31 → P (c i))
    (hblend : ∀ {x y : Values} {u : ℝ}, P x → P y → 0 ≤ u → u ≤ 1 → P (blend x y u))
    {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) : P (eval c m) := by
  unfold eval
  split
  · exact hblend (hc _ (by decide)) (hc _ (by decide)) (by linarith) (by linarith)
  split
  · exact hblend (hc _ (by decide)) (hc _ (by decide)) (by linarith) (by linarith)
  split
  · exact hblend (hblend (hc _ (by decide)) (hc _ (by decide)) (by norm_num) (by norm_num))
      (hc _ (by decide)) (by norm_num) (by norm_num)
  have hj : spanIndex m ≤ 27 := min_le_left _ _
  have hf : ∀ {x y : Values} {i j : ℕ}, P x → P y → P (blend x y (fraction m i j)) := by
    intro x y i j hx hy
    exact hblend hx hy (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))
  dsimp only [deBoor]
  repeat' first | apply hf | apply hc | omega

/-- Integer membership of each row is used before taking any real blend. -/
theorem control_mem {s t : Table} (hs : s.rows.length = 31) (ht : t.rows.length = 31)
    (i : ℕ) (hi : i < 31) :
    (s.rows[i]?.getD default, t.rows[i]?.getD default) ∈ s.rows.zip t.rows := by
  have h : i < (s.rows.zip t.rows).length := by rw [List.length_zip,hs,ht]; omega
  have hr := List.getElem_mem h
  rw [List.getElem_zip] at hr
  rw [List.getElem?_eq_getElem (show i < s.rows.length by omega),
      List.getElem?_eq_getElem (show i < t.rows.length by omega)]
  exact hr

theorem strict {d K H bound : Int} {tables : List Table}
    (hf : familyOK tables d K H bound = true) (hb : 0 < bound)
    {s t : Table} (hst : (s,t) ∈ tables.zip tables.tail)
    {w m : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 1) :
    StrictConcaveOn ℝ (Icc (0:ℝ) 1)
      (profile ((K:ℝ)/100) ((H:ℝ)/100) (parameter s t d w)
        ((eval (control s t w) m) Row.a₁) ((eval (control s t w) m) Row.a₂)) := by
  simp only [familyOK,Bool.and_eq_true,decide_eq_true_eq] at hf
  rcases hf with ⟨⟨⟨⟨hd,hK⟩,hKH⟩,hH⟩,hall⟩
  have hs : spanOK (controlOK d K H bound) s t = true := List.all_eq_true.mp hall _ hst
  simp only [spanOK,Bool.and_eq_true,beq_iff_eq] at hs
  have h₁ : (0:ℝ) < K := by exact_mod_cast hK
  have h₂ : (K:ℝ) < H := by exact_mod_cast hKH
  have h₃ : (H:ℝ) < 100 := by exact_mod_cast hH
  apply profile_strictConcave (by constructor <;> linarith) (by constructor <;> linarith)
  intro y hy
  let val (v : Values) := 1 + parameter s t d w *
    (v Row.a₁ * Q ((K:ℝ)/100) y + v Row.a₂ * Q ((H:ℝ)/100) y)
  have hb' : (0:ℝ) < bound := by exact_mod_cast hb
  refine lt_of_lt_of_le (show (0:ℝ) < (bound:ℝ)/1000000 by positivity) ?_
  apply eval_preserves (P := fun v => (bound:ℝ)/1000000 ≤ val v) _ _ hm hm'
  · intro i hi
    have hr := control_mem hs.1.1.2 hs.1.2 i hi
    exact row_sound (s := s) (t := t) (r := (s.rows[i]?.getD default, t.rows[i]?.getD default))
      hd hK hKH hH (List.all_eq_true.mp hs.2 _ hr) hw hw' hy.1 hy.2
  · intro x z u hx hz hu hu'
    have hx' := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu')
    have hz' := mul_le_mul_of_nonneg_left hz hu
    dsimp only [val,blend,lerp] at hx' hz' ⊢
    linarith only [hx',hz']

/-! ## Strict surplus under interpolation -/

theorem center_convex {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : 0 ≤ w) (hw' : w ≤ 1) :
    Split.center (lerp x y w) ≤ lerp (Split.center x) (Split.center y) w := by
  have hw₀ := sub_nonneg.mpr hw'
  let a := Real.sqrt (1+x)
  let b := Real.sqrt (1+y)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ht : lerp a b w ≤ Real.sqrt (1 + lerp x y w) := by
    have hA : a^2 = 1+x := Real.sq_sqrt (by positivity)
    have hB : b^2 = 1+y := Real.sq_sqrt (by positivity)
    rw [Real.le_sqrt (by unfold lerp; positivity) (by unfold lerp; positivity)]
    unfold lerp
    linarith only [hA,congrArg (fun q : ℝ => w*q) hA,
      congrArg (fun q : ℝ => w*q) hB, mul_nonneg (mul_nonneg hw hw₀) (sq_nonneg (a-b))]
  have hs : 0 ≤ lerp a b w := by unfold lerp; positivity
  apply le_trans (show Split.center (lerp x y w) ≤ 1/(2*(1+lerp a b w)) from
    one_div_le_one_div_of_le (by positivity) (by linarith only [ht]))
  change _ ≤ lerp (1/(2*(1+a))) (1/(2*(1+b))) w
  have h₁ : 0 < 1+a := by positivity
  have h₂ : 0 < 1+b := by positivity
  have h₃ : 0 < 1+lerp a b w := by positivity
  change _ ≤ (1-w)*(1/(2*(1+a))) + w*(1/(2*(1+b)))
  field_simp [h₁.ne',h₂.ne',h₃.ne']
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold lerp
  linarith only [mul_nonneg (mul_nonneg hw hw₀) (sq_nonneg (a-b))]

def middle (t : Table) : Values := fun a =>
  ((a (t.rows[14]?.getD default) + 4*a (t.rows[15]?.getD default) +
      a (t.rows[16]?.getD default) : ℤ) : ℝ) / ((6*unitScale : ℤ) : ℝ)

theorem middle_sound {ts : List Table} {labels : List ℤ} {d : ℤ}
    (hk : knotsOK ts labels d = true) {t : Table} (ht : t ∈ ts) :
    middle t Row.a₁ = 0 ∧ middle t Row.a₂ = 0 ∧
      Split.center ((t.label:ℝ)/d) < middle t Row.b ∧ 0 ≤ (t.label:ℝ)/d := by
  obtain ⟨x,y,z,rest,he,h₁,h₂,hm⟩ := knot_center hk ht
  have hx : t.rows[14]? = some x := by
    rw [show 14 = 14+0 from rfl, ← List.getElem?_drop, he]; rfl
  have hy : t.rows[15]? = some y := by
    rw [show 15 = 14+1 from rfl, ← List.getElem?_drop, he]; rfl
  have hz : t.rows[16]? = some z := by
    rw [show 16 = 14+2 from rfl, ← List.getElem?_drop, he]; rfl
  simp only [knotsOK, Bool.and_eq_true, decide_eq_true_eq] at hk
  have hok : tableOK d t = true := List.all_eq_true.mp hk.2 t ht
  simp only [tableOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hD : (0:ℝ) < d := by exact_mod_cast hk.1.1
  have hT : (0:ℝ) < t.label := by exact_mod_cast hok.1.1.1.2
  simp only [middle,hx,hy,hz,Option.getD_some,h₁,h₂,Int.cast_zero,zero_div]
  exact ⟨trivial,trivial,hm,by positivity⟩

theorem middle_interp (s t : Table) (w : ℝ) (a : Row → ℤ) :
    eval (control s t w) (1/2) a = lerp (middle s a) (middle t a) w := by
  unfold eval
  rw [if_neg (by norm_num),if_neg (by norm_num),if_pos rfl]
  unfold blend control entry lerp middle
  push_cast
  ring

theorem central {ts : List Table} {labels : List ℤ} {d : ℤ}
    (hk : knotsOK ts labels d = true) {s t : Table}
    (hst : (s,t) ∈ ts.zip ts.tail) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (k h : ℝ) :
    (profiles s t w k h).A₁ (1/2) = 0 ∧ (profiles s t w k h).A₂ (1/2) = 0 ∧
    Split.center (parameter s t d w) < (profiles s t w k h).B (1/2) := by
  obtain ⟨hs,ht⟩ := List.of_mem_zip hst
  obtain ⟨h₁,h₂,h₃,h₄⟩ := middle_sound hk hs
  obtain ⟨g₁,g₂,g₃,g₄⟩ := middle_sound hk (List.mem_of_mem_tail ht)
  dsimp only [profiles]
  rw [middle_interp,middle_interp,middle_interp,h₁,h₂,g₁,g₂]
  refine ⟨by simp [lerp],by simp [lerp],?_⟩
  rw [show parameter s t d w = lerp ((s.label:ℝ)/d) ((t.label:ℝ)/d) w by
    unfold parameter lerp; ring]
  apply lt_of_le_of_lt (center_convex h₄ g₄ hw hw')
  unfold lerp
  rcases hw'.eq_or_lt with he|he
  · simpa only [he,sub_self,zero_mul,one_mul,zero_add] using g₃
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₃ (sub_pos.mpr he))
      (mul_le_mul_of_nonneg_left g₃.le hw)

/-! ## The affine pieces at the two ends -/

def flat (u v : Row) : Prop := u.b = 0 ∧ u.a₁ = v.a₁ ∧ u.a₂ = v.a₂

theorem end_flat {r : List Row} (he : endOK r = true) :
    flat (r[0]?.getD default) (r[2]?.getD default) := by
  match r with
  | [] | [_] | [_,_] | [_,_,_] => contradiction
  | a :: b :: c :: d :: _ =>
    simp only [endOK,Bool.and_eq_true,beq_iff_eq] at he
    rcases he with ⟨⟨⟨⟨⟨⟨⟨⟨h₀,_⟩,_⟩,_⟩,h₁⟩,_⟩,_⟩,h₂⟩,_⟩
    exact ⟨h₀,h₁.symm,h₂.symm⟩

def flatAt (r : List Row) (i j : ℕ) : Prop :=
  flat (r[i]?.getD default) (r[j]?.getD default)

theorem table_flat {ts : List Table} {labels : List ℤ} {d : ℤ}
    (hk : knotsOK ts labels d = true) {t : Table} (ht : t ∈ ts) :
    flatAt t.rows 0 2 ∧ flatAt t.rows 30 28 := by
  simp only [knotsOK, Bool.and_eq_true] at hk
  have hok : tableOK d t = true := List.all_eq_true.mp hk.2 t ht
  simp only [tableOK, Bool.and_eq_true, beq_iff_eq] at hok
  have hlen := hok.1.1.1.1
  have hr := end_flat hok.1.2
  rw [List.getElem?_reverse (show 0 < t.rows.length by omega),
      List.getElem?_reverse (show 2 < t.rows.length by omega),hlen] at hr
  exact ⟨end_flat hok.1.1.2,hr⟩

theorem affine_value {s t : Table} (w : ℝ) {i j : ℕ}
    (hs : flatAt s.rows i j) (ht : flatAt t.rows i j) (z : ℝ) :
    let c := control s t w
    let q := blend (c i) (c j) z
    q Row.b = z * c j Row.b ∧ q Row.a₁ = c i Row.a₁ ∧ q Row.a₂ = c i Row.a₂ := by
  obtain ⟨hs₀,hs₁,hs₂⟩ := hs
  obtain ⟨ht₀,ht₁,ht₂⟩ := ht
  dsimp only [blend,control,entry,lerp]
  rw [hs₀,ht₀,hs₁,hs₂,ht₁,ht₂,Int.cast_zero]
  constructor
  · ring
  constructor <;> ring

/-- Simultaneous linear or constant formulas on each end interval.
No sign restriction is needed for extrapolated inputs. -/
theorem ends {ts : List Table} {labels : List ℤ} {d : ℤ}
    (hk : knotsOK ts labels d = true) {s t : Table}
    (hst : (s,t) ∈ ts.zip ts.tail) (w k h : ℝ) :
    let P := profiles s t w k h
    let c := control s t w
    (∀ m ≤ (1:ℝ)/200, P.B m = 200*m*c 2 Row.b ∧
      P.A₁ m = c 0 Row.a₁ ∧ P.A₂ m = c 0 Row.a₂) ∧
    (∀ m ≥ (199:ℝ)/200, P.B m = 200*(1-m)*c 28 Row.b ∧
      P.A₁ m = c 30 Row.a₁ ∧ P.A₂ m = c 30 Row.a₂) := by
  obtain ⟨hs,ht⟩ := List.of_mem_zip hst
  obtain ⟨hs₁,hs₂⟩ := table_flat hk hs
  obtain ⟨ht₁,ht₂⟩ := table_flat hk (List.mem_of_mem_tail ht)
  dsimp only [profiles]
  constructor
  · intro m hm
    rw [eval,if_pos hm]
    exact affine_value w hs₁ ht₁ _
  · intro m hm
    rw [eval,if_neg (by linarith),if_pos hm]
    exact affine_value w hs₂ ht₂ _

end NoiseStability.Spline
end
end


/- Module Boundary -/
section
/-!
# From positive noise to the outside boundary

The limit uses the explicitly differentiated noise polynomial. The quantitative
result has separate inputs for the far regime and the two horizontal bounds.
No monotonicity of distance to a dictator under sorting is presumed.
-/

noncomputable section
namespace NoiseStability
open Filter Topology Compression Removal

variable {n : ℕ} {f g : Cube n → ℝ} {α : ℝ}

theorem half_variation (hf : Boolean f) (hb : Balanced f) :
    Tendsto (fun p : ℝ => (half (1-2*p) f - 1/2) / Real.sqrt p)
      (𝓝[>] 0) (𝓝 (boundary (1/2) f)) := by
  unfold Balanced at hb
  simpa only [half, score, Real.sqrt_eq_rpow, hb] using
    first_variation hf (α := 1/2) (by norm_num) (by norm_num)

theorem boundary_order (hf : Boolean f) (hb : Balanced f) (hg : Boolean g)
    (hg' : Balanced g) (he : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → half ρ f ≤ half ρ g) :
    boundary (1/2) f ≤ boundary (1/2) g := by
  apply le_of_tendsto_of_tendsto (half_variation hf hb) (half_variation hg hg')
  have h : ∀ᶠ p : ℝ in 𝓝[>] 0, p < 1/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [h, self_mem_nhdsWithin] with p hp hp0
  have h0 : 0 < p := hp0
  exact div_le_div_of_nonneg_right (sub_le_sub (he (1-2*p)
    (by linarith) (by linarith)) le_rfl) (Real.sqrt_nonneg _)

theorem boundary_of_half (hf : Boolean f) (hb : Balanced f)
    (he : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → benchmark ρ ≤ half ρ f) :
    1/2 ≤ boundary (1/2) f := by
  let d := coordinate (0 : Fin 1) true
  have hu := half_variation (coordinate_boolean (0 : Fin 1) true) (coordinate_balanced _ _)
  rw [boundary_coordinate] at hu
  apply le_of_tendsto_of_tendsto hu (half_variation hf hb)
  have h : ∀ᶠ p : ℝ in 𝓝[>] 0, p < 1/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [h, self_mem_nhdsWithin] with p hp hp0
  have h0 : 0 < p := hp0
  have hd : half (1-2*p) d = benchmark (1-2*p) :=
    score_dictator _ _ (coordinate_dictator _ _)
  exact div_le_div_of_nonneg_right (sub_le_sub
    (hd.le.trans (he _ (by linarith) (by linarith))) le_rfl) (Real.sqrt_nonneg _)

lemma degree_gap (hf : Boolean f) (x : Cube n) : degree f x = 0 ∨ 1 ≤ degree f x := by
  by_cases h : ∀ i : Fin n, f (reflect i x) = 0
  · exact Or.inl (Finset.sum_eq_zero (fun i _ => h i))
  push_neg at h
  obtain ⟨i,hi⟩ := h
  have hv : f (reflect i x) = 1 := (hf _).resolve_left hi
  exact Or.inr (hv.ge.trans (Finset.single_le_sum
    (f := fun j => f (reflect j x)) (fun j _ => (hf.mem _).1) (Finset.mem_univ i)))

theorem boundary_mono (hf : Boolean f) (ha : 1/2 ≤ α) :
    boundary (1/2) f ≤ boundary α f := by
  apply avg_mono
  intro x
  split
  · rcases degree_gap hf x with hz | h
    · rw [hz, Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0),
        Real.zero_rpow (by linarith : α ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_le h ha
  · exact le_rfl

namespace Boundary

def dist (f : Cube n → ℝ) (i : Fin n) (b : Bool) := disagreement f (coordinate i b)

private def err (f : Cube n → ℝ) (i : Fin n) (b : Bool) (x : Cube n) : ℝ :=
  if f x = coordinate i b x then 0 else 1

lemma other (hf : Boolean f) {i j : Fin n} (h : j ≠ i) (b : Bool) :
    dist (sortBit i f) j b = dist f j b := by
  have hw (x : Cube n) : err (sortBit i f) j b x + err (sortBit i f) j b (reflect i x) =
      err f j b x + err f j b (reflect i x) := by
    simp only [err, coordinate, reflect_other h, sortBit, reflect_at, reflect_twice]
    rcases Bool.eq_false_or_eq_true (x i) with hi | hi <;> rcases hf x with h₁|h₁ <;>
      rcases hf (reflect i x) with h₂|h₂ <;> by_cases hj : x j = b <;> norm_num [hi,h₁,h₂,hj]
  have ha := avg_pair i (err (sortBit i f) j b)
  simp_rw [hw] at ha
  rw [avg_pair] at ha
  change avg (err (sortBit i f) j b) = avg (err f j b)
  linarith only [ha]

lemma either_sign (hf : Boolean f) (i : Fin n) : ∃ b, dist f i b ≤ 1/2 := by
  have hw : (fun x => err f i true x + err f i false x) = fun _ => (1:ℝ) := by
    funext x
    rcases hf x with h|h <;> cases hx : x i <;> norm_num [err, h, coordinate, hx]
  have hh := congrArg avg hw
  rw [avg_add, avg_const] at hh
  by_cases h : dist f i true ≤ 1/2
  · exact ⟨true,h⟩
  change ¬ avg (err f i true) ≤ 1/2 at h
  exact ⟨false, show avg (err f i false) ≤ 1/2 by linarith⟩

/-- At the time a coordinate is sorted, both of its old distances are
still the original ones. All later sorts preserve its new distance. -/
def Record (f g : Cube n → ℝ) (i : Fin n) : Prop :=
  ∃ v : Cube n → ℝ, Boolean v ∧ Balanced v ∧ boundary (1/2) v ≤ boundary (1/2) f ∧
    (∀ b, dist v i b = dist f i b) ∧ dist (sortBit i v) i true = dist g i true

theorem sorting (hf : Boolean f) (hb : Balanced f) (s : Finset (Fin n)) :
    ∃ g : Cube n → ℝ, Boolean g ∧ Balanced g ∧ Up s g ∧
      boundary (1/2) g ≤ boundary (1/2) f ∧ (∀ i ∈ s, Record f g i) ∧
      (∀ i ∉ s, ∀ b, dist g i b = dist f i b) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨f,hf,hb,?_,le_rfl,by simp,fun _ _ _ => rfl⟩
    intro x y _ h
    rw [show x = y from funext (fun j => h j (by simp))]
  | insert i s hi ih =>
    obtain ⟨g, bg, dg, ug, hg, hr, hn⟩ := ih
    have ds : Balanced (sortBit i g) := (avg_sort i g).trans dg
    have bs := sort_boolean i bg
    refine ⟨sortBit i g, bs, ds, up_sort ug i, ?_, ?_, ?_⟩
    · exact (boundary_order bs ds bg dg (fun _ a b => (compress_bit a b bg i).1)).trans hg
    · intro j hj
      by_cases he : j = i
      · subst j
        exact ⟨g,bg,dg,hg,hn i hi,rfl⟩
      obtain ⟨v,bv,dv,hv,ev,es⟩ := hr j ((Finset.mem_insert.mp hj).resolve_left he)
      exact ⟨v,bv,dv,hv,ev,es.trans (other bg he true).symm⟩
    · intro j hj b
      rw [Finset.mem_insert, not_or] at hj
      exact (other bg hj.1 b).trans (hn j hj.2 b)

def FarEstimate : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 → Real.sqrt (1-ρ^2) ≤ 1/400 → HighInputs ρ

theorem far_limit (C : FarEstimate) (hf : Boolean f) (hb : Balanced f)
    (hm : Monotone f) (hd : Far f (1/125)) : 50012/100000 ≤ boundary (1/2) f := by
  let s := fun p : ℝ => 2 * Real.sqrt p * Real.sqrt (1-p)
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hq := (tendsto_const_nhds (x := (1:ℝ)) |>.sub hp).sqrt
  have hs : Tendsto s (𝓝[>] 0) (𝓝 0) := by
    simpa [s] using ((tendsto_const_nhds (x := (2:ℝ))).mul hp.sqrt).mul hq
  have H : Tendsto (fun p : ℝ => 50012/100000 * Real.sqrt (1-p) / (1+12/100*s p))
      (𝓝[>] 0) (𝓝 (50012/100000)) := by
    have hd' := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (12/100:ℝ))).mul hs)
    simpa using (((tendsto_const_nhds (x := (50012/100000:ℝ))).mul hq).div hd' (by norm_num))
  apply le_of_tendsto_of_tendsto H (half_variation hf hb)
  filter_upwards [self_mem_nhdsWithin, hp.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/400))] with p h0 h1 h2
  have hp0 : 0 < p := h0
  have hp1 : p < 1/2 := h1
  have hs0 : s p < 1/400 := h2
  have he : Real.sqrt (1-(1-2*p)^2) = s p := by
    have he' : 1-(1-2*p)^2 = (s p)^2 := by
      unfold s
      rw [mul_pow, mul_pow, Real.sq_sqrt hp0.le, Real.sq_sqrt (by linarith)]
      ring
    rw [he', Real.sqrt_sq (by unfold s; positivity)]
  have h := C (1-2*p) (by linarith) (by linarith) (he.le.trans hs0.le) hf hm hb hd
  rw [he, highBound] at h
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hp0)]
  have hc : 50012/100000 * Real.sqrt (1-p) / (1+12/100*s p) * Real.sqrt p =
      25006/100000*s p / (1+12/100*s p) := by unfold s; ring
  rw [hc]
  linarith only [h]

/-! ## The contribution within a section

Here the normalization remains that of the full cube. Thus the right
sides in Horizontal are one half of the corresponding slice bounds.
-/

def hor (f : Cube n → ℝ) (i : Fin n) (x : Cube n) := degree f x - f (reflect i x)

def localCost (f : Cube n → ℝ) (i : Fin n) (b : Bool) (j : ℝ) (x : Cube n) : ℝ :=
  if x i = b ∧ f x = 0 then Real.sqrt (j + hor f i x) - Real.sqrt j else 0

def D (t : ℝ) := (18/10)*t*(1-t)/(1+7*t)

structure Horizontal : Prop where
  small : ∀ {k : ℕ} {v : Cube k → ℝ}, Boolean v → Balanced v →
    ∀ (i : Fin k) (b : Bool), dist v i b ≤ 1/100 →
      dist v i b + min (28/100 * dist v i b) (12/100000) ≤ avg (localCost v i b 0)
  shifted : ∀ {k : ℕ} {v : Cube k → ℝ}, Boolean v → Balanced v →
    ∀ (i : Fin k) (b : Bool), 1/100 ≤ dist v i b → dist v i b ≤ 1/2 →
      D (dist v i b)/2 ≤ avg (localCost v i (!b) 1)

lemma hor_nonneg (hf : Boolean f) (i : Fin n) (x : Cube n) : 0 ≤ hor f i x :=
  sub_nonneg.mpr (Finset.single_le_sum (f := fun j => f (reflect j x))
    (fun _ _ => (hf.mem _).1) (Finset.mem_univ i))

def price (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  if f x = 0 then Real.sqrt (degree f x) else 0

private lemma paired (v w : Cube n → ℝ) (i : Fin n)
    (h : ∀ x, 1 ≤ v x + w x + (v (reflect i x) + w (reflect i x))) :
    1/2 ≤ avg v + avg w := by
  have h' := avg_mono (f := fun _ => (1:ℝ))
    (g := fun x => v x + w x + (v (reflect i x) + w (reflect i x))) h
  rw [avg_const, avg_pair i (fun x => v x + w x), avg_add] at h'
  linarith only [h']

lemma bound_small (hf : Boolean f) (i : Fin n) (b : Bool) :
    1/2 - dist f i b + avg (localCost f i b 0) ≤ boundary (1/2) f := by
  let v : Cube n → ℝ := fun x => if x i ≠ b ∧ f x = 0 then f (reflect i x) else 0
  have h₁ : 1/2 ≤ avg v + dist f i b := by
    apply paired v (err f i b) i
    intro x
    simp only [v, err, coordinate, reflect_at, reflect_twice]
    cases b <;> rcases Bool.eq_false_or_eq_true (x i) with hi | hi <;> rcases hf x with hx | hx <;>
      rcases hf (reflect i x) with hy | hy <;> norm_num [hi,hx,hy]
  have h₂ : avg (fun x => v x + localCost f i b 0 x) ≤ avg (price f) := by
    apply avg_mono
    intro x
    have hh := hor_nonneg hf i x
    by_cases hx : f x = 0
    · by_cases hi : x i = b
      · simp [v, localCost, price, hi, hx, hor, sub_le_self _ (hf.mem (reflect i x)).1,
          Real.sqrt_le_sqrt (sub_le_self (degree f x) (hf.mem (reflect i x)).1)]
      · have he : f (reflect i x) ≤ Real.sqrt (degree f x) := by
          rcases hf (reflect i x) with h|h
          · rw [h]
            apply Real.sqrt_nonneg
          · rw [h]
            exact Real.one_le_sqrt.mpr (by unfold hor at hh; linarith)
        simpa [v, localCost, price, hi, hx] using he
    · simp [v, price, localCost, hx]
  rw [avg_add] at h₂
  have he : boundary (1/2) f = avg (price f) := by
    unfold boundary price
    simp only [Real.sqrt_eq_rpow]
  rw [he]
  linarith only [h₁,h₂]

lemma bound_large (hf : Boolean f) (i : Fin n) (b : Bool) :
    1/2 - dist (sortBit i f) i true + avg (localCost f i b 1) ≤ boundary (1/2) f := by
  let v : Cube n → ℝ := fun x => if f x = 0 then f (reflect i x) else 0
  have h₁ : 1/2 ≤ avg v + dist (sortBit i f) i true := by
    apply paired v (err (sortBit i f) i true) i
    intro x
    simp only [v, err, coordinate, sortBit, reflect_at, reflect_twice]
    rcases Bool.eq_false_or_eq_true (x i) with hi | hi <;> rcases hf x with hx | hx <;>
      rcases hf (reflect i x) with hy | hy <;> norm_num [hi,hx,hy]
  have h₂ : avg (fun x => v x + localCost f i b 1 x) ≤ avg (price f) := by
    apply avg_mono
    intro x
    have hh := hor_nonneg hf i x
    unfold hor at hh
    by_cases hx : f x = 0
    · by_cases hi : x i = b
      · rcases hf (reflect i x) with h|h
        · have hn : 0 ≤ degree f x := by linarith
          have hle : Real.sqrt (1+degree f x) ≤ 1 + Real.sqrt (degree f x) := by
            apply le_of_sq_le_sq _ (by positivity)
            rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt hn]
            linarith [Real.sqrt_nonneg (degree f x)]
          simp [v, localCost, price, hi, hx, hor, h]
          linarith
        · simp [v, localCost, price, hi, hx, hor, h,
            show 1+(degree f x-1) = degree f x by ring]
      · have he : f (reflect i x) ≤ Real.sqrt (degree f x) := by
          rcases hf (reflect i x) with h|h
          · rw [h]
            apply Real.sqrt_nonneg
          · rw [h]
            exact Real.one_le_sqrt.mpr (by linarith)
        simpa [v, localCost, price, hi, hx] using he
    · simp [v, price, localCost, hx]
  rw [avg_add] at h₂
  have he : boundary (1/2) f = avg (price f) := by
    unfold boundary price
    simp only [Real.sqrt_eq_rpow]
  rw [he]
  linarith only [h₁,h₂]

lemma D_bound {t : ℝ} (h : 1/100 ≤ t) (h' : t ≤ 1/2) : 1624/100000 ≤ D t := by
  unfold D
  rw [le_div_iff₀ (by linarith)]
  linarith only [h,h',mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]

/-- The existential form equals the bound with the minimum distance.
In the reverse direction one can choose a nearest signed coordinate. -/
def Quantitative (α : ℝ) (f : Cube n → ℝ) : Prop :=
  ∃ (i : Fin n) (b : Bool), 1/2 + min (28/100 * dist f i b) (12/100000) ≤ boundary α f

theorem quantitative (C : FarEstimate) (L : Horizontal) (hn : 0 < n)
    (hf : Boolean f) (hb : Balanced f) (ha : 1/2 ≤ α) : Quantitative α f := by
  obtain ⟨g,bg,dg,mg,hg,hr,_⟩ := sorting hf hb Finset.univ
  have hα := boundary_mono hf ha
  by_cases h : Far g (1/125)
  · have hm : Monotone g := fun x y hxy => mg x y hxy (by simp)
    have hl := far_limit C bg dg hm h
    refine ⟨⟨0,hn⟩, true, ?_⟩
    exact (add_le_add le_rfl (min_le_right _ _)).trans (by linarith)
  unfold Far at h
  push_neg at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨v,bv,dv,hv,ev,es⟩ := hr i (Finset.mem_univ _)
  obtain ⟨b,ht⟩ := either_sign bv i
  refine ⟨i,b,?_⟩
  rw [← ev b]
  rcases le_total (dist v i b) (1/100) with hu | hu
  · have ha' := bound_small bv i b
    have he := L.small bv dv i b hu
    linarith only [ha',he,hv,hα]
  · have ha' := bound_large bv i (!b)
    have he := L.shifted bv dv i b hu ht
    have hd := D_bound hu ht
    have hdist : dist (sortBit i v) i true < 1/125 := es.trans_lt hi
    exact (add_le_add le_rfl (min_le_right _ _)).trans (by linarith)

theorem rigidity (h : Quantitative α f) :
    boundary α f = 1/2 ↔ Dictator f := by
  constructor
  · intro he
    by_contra hn
    obtain ⟨i,b,hi⟩ := h
    have hd : 0 < dist f i b := dist_pos hn i b
    have hm : 0 < min (28/100 * dist f i b) (12/100000) :=
      lt_min (by positivity) (by norm_num)
    linarith only [he,hi,hm]
  · rintro ⟨i,b,he⟩
    rw [show f = coordinate i b from funext he, boundary_coordinate]

end Boundary
end NoiseStability
end
end


/- Module ReverseApp -/
section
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
end
end


/- Module SplineBridge -/
section
/-!
# Using the Section 11 tables in the dimension induction

`select` supplies adjacent tables at every parameter in the two windows.
Each such choice determines all three mean-dependent profiles. Its
endpoints, center, strict surplus, affine pieces and concavity are proved
here. The remaining hypotheses are collected in `Numerics`.
-/

noncomputable section
namespace NoiseStability.Spline
open Certificates Bridge Set

set_option maxHeartbeats 1000000

def tables (small : Bool) := if small then gTables else kTables
def labels (small : Bool) := if small then gLabels else kLabels
def scale (small : Bool) : ℤ := if small then 100000 else 1000
def pole₁ (small : Bool) : ℤ := if small then 50 else 30
def pole₂ (small : Bool) : ℤ := if small then 94 else 85
def lowerBound (small : Bool) : ℤ := if small then 113888 else 108316

def Window (ρ : ℝ) (small : Bool) : Prop :=
  if small then 1/400 ≤ s ρ ∧ s ρ ≤ 7/100
  else 7/100 ≤ s ρ ∧ s ρ ≤ 13/40

structure Selection (ρ : ℝ) (small : Bool) where
  window : Window ρ small
  A : Table
  B : Table
  w : ℝ
  pair : (A,B) ∈ (tables small).zip (tables small).tail
  lo : 0 ≤ w
  hi : w ≤ 1
  param : s ρ = parameter A B (scale small) w

private theorem crosses (a b : Table) (l : List Table) {z : ℝ}
    (ha : (a.label:ℝ) ≤ z) (hb : z ≤ ((b::l).getLast (by simp)).label) :
    ∃ u v, (u,v) ∈ (a::b::l).zip (b::l) ∧ (u.label:ℝ) ≤ z ∧ z ≤ v.label := by
  induction l generalizing a b with
  | nil => exact ⟨a,b,List.mem_cons_self,ha,hb⟩
  | cons c l ih =>
    rcases le_total z (b.label:ℝ) with h|h
    · exact ⟨a,b,List.mem_cons_self,ha,h⟩
    obtain ⟨u,v,hp,hu,hv⟩ := ih b c h hb
    exact ⟨u,v,List.mem_cons_of_mem _ hp,hu,hv⟩

private theorem weight {a b : Table} {d : ℤ} {r : ℝ} (hd : 0 < d)
    (ha : (a.label:ℝ) ≤ (d:ℝ)*r) (hb : (d:ℝ)*r ≤ b.label) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ r = parameter a b d w := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rcases (ha.trans hb).eq_or_lt with he|he
  · refine ⟨0,le_rfl,zero_le_one,?_⟩
    rw [parameter,eq_div_iff hd'.ne']
    unfold lerp
    linarith only [he,ha,hb]
  have h := sub_pos.mpr he
  refine ⟨((d:ℝ)*r - a.label)/((b.label:ℝ)-a.label),div_nonneg (sub_nonneg.mpr ha) h.le,
    (div_le_one h).mpr (by linarith only [hb]),?_⟩
  rw [parameter,eq_div_iff hd'.ne']
  unfold lerp
  field_simp [h.ne']
  ring

/-- The g-family begins at 15/100000 and is used starting at 1/400. -/
theorem select {ρ : ℝ} {small : Bool} (hw : Window ρ small) :
    Nonempty (Selection ρ small) := by
  have cross : ∃ u v, (u,v) ∈ (tables small).zip (tables small).tail ∧
      (u.label:ℝ) ≤ (scale small:ℝ)*s ρ ∧ (scale small:ℝ)*s ρ ≤ v.label := by
    cases small
    · change 7/100 ≤ s ρ ∧ s ρ ≤ 13/40 at hw
      apply crosses k70 k80 (kTables.drop 2)
      · change ((70:ℤ):ℝ) ≤ ((1000:ℤ):ℝ)*s ρ
        push_cast
        linarith [hw.1]
      · change ((1000:ℤ):ℝ)*s ρ ≤ ((325:ℤ):ℝ)
        push_cast
        linarith [hw.2]
    · change 1/400 ≤ s ρ ∧ s ρ ≤ 7/100 at hw
      apply crosses g15 g500 (gTables.drop 2)
      · change ((15:ℤ):ℝ) ≤ ((100000:ℤ):ℝ)*s ρ
        push_cast
        linarith [hw.1]
      · change ((100000:ℤ):ℝ)*s ρ ≤ ((7000:ℤ):ℝ)
        push_cast
        linarith [hw.2]
  obtain ⟨u,v,hp,hu,hv⟩ := cross
  obtain ⟨w,hl,hh,he⟩ := weight (a := u) (b := v) (d := scale small)
    (by cases small <;> decide) hu hv
  exact ⟨⟨hw,u,v,w,hp,hl,hh,he⟩⟩

/-- Existence over the union of the two windows. -/
theorem select_any {ρ : ℝ} (hl : 1/400 ≤ s ρ) (hu : s ρ ≤ 13/40) :
    ∃ small, Nonempty (Selection ρ small) := by
  rcases le_total (s ρ) (7/100) with h|h
  · exact ⟨true, select (by exact And.intro hl h)⟩
  · exact ⟨false, select (by exact And.intro h hu)⟩

variable {ρ : ℝ} {small : Bool}

namespace Selection
variable (S : Selection ρ small)

def P : Split.Profiles :=
  profiles S.A S.B S.w ((pole₁ small:ℝ)/100) ((pole₂ small:ℝ)/100)

theorem regime : Regime ρ S.P small := by
  have h := S.window
  cases small <;> simp only [Window,Regime,P,profiles,pole₁,pole₂,
    Bool.false_eq_true,↓reduceIte,Int.cast_ofNat,and_true] at h ⊢ <;> exact h

private theorem knot (b : Bool) : knotsOK (tables b) (labels b) (scale b) = true := by
  cases b
  · exact k_knots
  · exact g_knots

private theorem family (b : Bool) :
    familyOK (tables b) (scale b) (pole₁ b) (pole₂ b) (lowerBound b) = true := by
  cases b
  · exact k_coefficients
  · exact g_coefficients

theorem center : S.P.A₁ (1/2) = 0 ∧ S.P.A₂ (1/2) = 0 ∧ 0 < delta ρ S.P := by
  have h := central (knot small) S.pair S.lo S.hi ((pole₁ small:ℝ)/100) ((pole₂ small:ℝ)/100)
  refine ⟨h.1,h.2.1,?_⟩
  rw [delta,S.param]
  exact sub_pos.mpr h.2.2

theorem straight : Straight S.P 0 (1/200) ∧ Straight S.P (199/200) 1 ∧
    S.P.B 0 = 0 ∧ S.P.B 1 = 0 := by
  obtain ⟨hl,hr⟩ := ends (knot small) S.pair S.w ((pole₁ small:ℝ)/100) ((pole₂ small:ℝ)/100)
  let c := control S.A S.B S.w
  refine ⟨⟨0,200*c 2 Row.b,c 0 Row.a₁,c 0 Row.a₂,?_⟩,
    ⟨200*c 28 Row.b,-200*c 28 Row.b,c 30 Row.a₁,c 30 Row.a₂,?_⟩,?_,?_⟩
  · intro m _ hm
    obtain ⟨he,h₁,h₂⟩ := hl m hm
    refine ⟨he.trans ?_,h₁,h₂⟩
    unfold c
    ring
  · intro m hm _
    obtain ⟨he,h₁,h₂⟩ := hr m hm
    refine ⟨he.trans ?_,h₁,h₂⟩
    unfold c
    ring
  · exact (hl 0 (by norm_num)).1.trans (by ring)
  · exact (hr 1 (by norm_num)).1.trans (by ring)

theorem strictConcave (m : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1) :
    StrictConcaveOn ℝ (Icc (0:ℝ) 1) (value ρ S.P m) := by
  have h := strict (family small) (by cases small <;> decide) S.pair S.lo S.hi hm hm'
  rw [← S.param] at h
  exact h

/-- The field expected by `Bridge.Checks.concave`. -/
theorem concave (m a b t : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t) * value ρ S.P m a + t * value ρ S.P m b ≤ value ρ S.P m ((1-t)*a + t*b) := by
  exact (S.strictConcave m hm hm').concaveOn.2 ⟨ha,ha'⟩ ⟨hb,hb'⟩
    (sub_nonneg.mpr ht') ht (by ring)

end Selection

/-- Outstanding comparisons for these particular profiles.  The five
small-window implications are vacuous in the k-family. -/
structure Numerics (S : Selection ρ small) where
  base : BaseSix ρ S.P small
  feasible : ∀ m x : ℝ, 1/400 ≤ m → m ≤ 399/400 → 0 < x → Guard small m x →
    ∃ K Q : ℝ, 0 < K ∧ 2 * s ρ * x * |Q| ≤ 1 - K * x ^ 2 ∧
      Split.WholeSquare (state ρ m x K Q) S.P
  slope : ℝ
  gain : ℝ
  positive : small = true → ∀ m : ℝ,
    (55/100 ≤ m ∧ m ≤ 85/100) ∨ (86/100 ≤ m ∧ m ≤ 91/100) →
      0 ≤ S.P.A₁ m ∧ 0 ≤ S.P.A₂ m
  lines : small = true → ∀ m : ℝ, Lines m (S.P.B m)
  or_line : small = true → ∀ m : ℝ, 11/16 ≤ m → m ≤ 13/16 →
    S.P.B m < 176776/1000000 - s ρ / 16 - slope * (m-3/4) + gain
  radial : small = true → ∀ {n : ℕ} (f : Cube (n+7) → ℝ), Boolean f → Monotone f →
    Shifted f → Lines (avg f) (Y ρ f) → Extra true (avg f) (width f)
  annulus : small = true → ∀ {n : ℕ} (f : Cube (n+7) → ℝ), Boolean f → Monotone f →
    Shifted f → 1/80 ≤ Bridge.dist f (topOR (n+5)) → Bridge.dist f (topOR (n+5)) ≤ 1/16 →
      Y ρ (topOR (n+5)) - slope * (avg f - 3/4) + gain ≤ Y ρ f

namespace Numerics
variable {S : Selection ρ small} (N : Numerics S)

/-- Assemble the inputs of the induction using the verified shape fields. -/
def checks : Checks ρ where
  P := S.P
  small := small
  regime := S.regime
  center₁ := S.center.1
  center₂ := S.center.2.1
  surplus := S.center.2.2
  left := S.straight.1
  right := S.straight.2.1
  concave := S.concave
  base := N.base
  feasible := N.feasible
  slope := N.slope
  gain := N.gain
  positive := N.positive
  lines := N.lines
  or_line := N.or_line
  radial := N.radial
  annulus := N.annulus

include N in
theorem stability (hρ : 0 < ρ) (hρ' : ρ < 1) {n : ℕ} {f : Cube n → ℝ}
    (hf : Boolean f) (hb : Balanced f) :
    benchmark ρ ≤ half ρ f ∧ (half ρ f = benchmark ρ ↔ Dictator f) :=
  Checks.stability hρ hρ' N.checks hf hb

end Numerics
end NoiseStability.Spline
end
end


/- Module ShiftScalar -/
section
/-!
# The shifted boundary comparison for j = 1

The substitution t = x + z makes all coefficients nonnegative apart from
one quadratic term. Completing a square proves the claim on the larger
cone 0 ≤ x ≤ t. The proof includes the case x = 0.
-/
noncomputable section
namespace NoiseStability.ShiftScalar
open Boundary

def remPoly (x z : ℝ) :=
  (490*x^2-5)^2 + 521*x^2 + 32340*x^3 + 330*x +
  2941225*z^6 + z^5*(17647350*x + 2521050) +
  z^4*(38235925*x^2 + 12605250*x + 932127) +
  z^3*(35294700*x^3 + 21849100*x^2 + 3449796*x + 148820) +
  z^2*(11764900*x^4 + 15126300*x^3 + 4004574*x^2 + 327012*x + 9951) +
  z*(3361400*x^4 + 1666980*x^3 + 170716*x^2 + 8022*x + 402)

set_option maxHeartbeats 4000000 in
lemma square (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    (2*D (x+z)-D (x+z+x)+2*x)^2 ≤ (D z+2*x)^2+4*x^2 := by
  let M := (1+7*z)^2 * (1+7*(x+z))^2 * (1+7*(x+z+x))^2
  have hM : 0 < M := by unfold M; positivity
  apply sub_nonneg.mp
  apply le_of_mul_le_mul_left _ (show 0 < 25*M by positivity)
  rw [mul_zero]
  calc
    0 ≤ 4*x^2*remPoly x z := by unfold remPoly; positivity
    _ = _ := by
      unfold remPoly D M
      field_simp
      ring

theorem scalar (t x : ℝ) (hx : 0 ≤ x) (h : x ≤ t) (_ : t+x ≤ 1) :
    2*D t ≤ D (t+x) + Real.sqrt ((D (t-x)+2*x)^2+4*x^2) - 2*x := by
  have hh := square x (t-x) hx (sub_nonneg.mpr h)
  rw [show x+(t-x) = t by ring] at hh
  have hle : 2*D t-D (t+x)+2*x ≤ Real.sqrt ((D (t-x)+2*x)^2+4*x^2) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    exact hh
  linarith only [hle]

end NoiseStability.ShiftScalar
end
end


/- Module Shifted -/
section
/-!
# The shifted outside boundary, shift one

The Euclidean norm is bounded below by a supporting linear functional.
This directly counts the signed difference of the two sections. It avoids
the need to select a subset of prescribed mass. The only scalar input is
the displayed one-dimensional comparison for shifted boundaries.
-/

noncomputable section

namespace NoiseStability.Shifted

open Second (prepend)
open Boundary (D)

variable {n : ℕ}

def cost (f : Cube n → ℝ) : ℝ :=
  avg (fun x => if f x = 0 then Real.sqrt (1 + degree f x) - 1 else 0)

private def term (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  if f x = 0 then Real.sqrt (1 + degree f x) - 1 else 0

private def added (f g : Cube n → ℝ) (x : Cube n) : ℝ :=
  if f x = 0 then Real.sqrt (1 + (degree f x + g x)) - 1 else 0

theorem degree_prepend (f : Cube (n+1) → ℝ) (b : Bool) (y : Cube n) :
    degree f (prepend b y) = f (prepend (!b) y) + degree (fun z => f (prepend b z)) y := by
  have h₀ : Function.update (prepend b y) 0 (!(prepend b y 0)) = prepend (!b) y := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp
  have h₁ (i : Fin n) :
      Function.update (prepend b y) i.succ (!(prepend b y i.succ)) =
        prepend b (Function.update y i (!(y i))) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
      simp
    · by_cases he : k = i
      · subst k
        simp
      · rw [Function.update_of_ne ((Fin.succ_injective n).ne he), Second.prepend_succ,
          Second.prepend_succ, Function.update_of_ne he]
  unfold degree
  rw [Fin.sum_univ_succ]
  simp only [h₀,h₁]

private theorem cost_split (f : Cube (n+1) → ℝ) :
    2 * cost f = avg (added (fun z => f (prepend false z)) (fun z => f (prepend true z))) +
      avg (added (fun z => f (prepend true z)) (fun z => f (prepend false z))) := by
  have h (b : Bool) (x : Cube n) : term f (prepend b x) =
      added (fun z => f (prepend b z)) (fun z => f (prepend (!b) z)) x := by
    unfold term added
    rw [degree_prepend, add_comm (f (prepend (!b) x))]
  change 2 * avg (term f) = _
  rw [Second.avg_split]
  simp only [h, Bool.not_false, Bool.not_true]
  ring

private theorem nonneg {f : Cube n → ℝ} (hf : Boolean f) (x : Cube n) :
    0 ≤ term f x := by
  unfold term
  split
  · apply sub_nonneg.mpr
    have hd : 0 ≤ degree f x := Finset.sum_nonneg (fun _ _ => (hf.mem _).1)
    simpa using Real.sqrt_le_sqrt (show 1 ≤ 1 + degree f x by linarith)
  · exact le_rfl

private theorem added_ge {f g : Cube n → ℝ} (hg : Boolean g) :
    cost f ≤ avg (added f g) := by
  apply avg_mono
  intro x
  unfold added
  split
  · apply sub_le_sub_right
    apply Real.sqrt_le_sqrt
    linarith only [(hg.mem x).1]
  · exact le_rfl

private theorem norm_support (A B C z : ℝ) (hC : 0 ≤ C) (hC₂ : C^2 = A^2 + B^2)
    (hz : 0 ≤ z) : A * Real.sqrt z + B ≤ C * Real.sqrt (z+1) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow C, Real.sq_sqrt (by positivity : 0 ≤ z+1), hC₂, add_sq, mul_pow,
    Real.sq_sqrt hz]
  have h : 0 ≤ (A - B*Real.sqrt z)^2 := sq_nonneg _
  rw [sub_sq,mul_pow B,Real.sq_sqrt hz] at h
  linarith only [h]

private theorem support {f g : Cube n → ℝ} (hf : Boolean f) (hg : Boolean g)
    (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hC₂ : C^2 = A^2 + B^2)
    (x : Cube n) :
    A * term f x + (A+B-C) * (g x - f x) ≤ C * added f g x := by
  have hAC : A ≤ C := le_of_sq_le_sq (by linarith only [hC₂,sq_nonneg B]) hC
  have hsum : C ≤ A+B := le_of_sq_le_sq (by linarith only [hC₂,mul_nonneg hA hB])
    (add_nonneg hA hB)
  have hd : 0 ≤ degree f x := Finset.sum_nonneg (fun _ _ => (hf.mem _).1)
  have hn := nonneg hf x
  unfold term at hn ⊢
  unfold added
  rcases hf x with h | h <;> rcases hg x with h' | h'
  · simp only [h,h',↓reduceIte,add_zero,sub_self,mul_zero] at hn ⊢
    exact mul_le_mul_of_nonneg_right hAC hn
  · simp only [h,h',↓reduceIte]
    rw [← add_assoc 1 (degree f x) 1]
    linarith only [norm_support A B C (1 + degree f x) hC hC₂ (by positivity)]
  · norm_num [h,h']
    linarith only [hsum]
  · simp [h,h']

private theorem strengthened {f g : Cube n → ℝ} (hf : Boolean f) (hg : Boolean g)
    {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) (hgap : avg g - avg f = 2*x) (h : u ≤ cost f) :
    Real.sqrt ((u+2*x)^2+4*x^2) - 2*x ≤ avg (added f g) := by
  let A := u+2*x
  let B := 2*x
  let C := Real.sqrt ((u+2*x)^2+4*x^2)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hC₂ : C^2 = A^2+B^2 := by
    unfold C A B
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hav := avg_mono (support hf hg A B C hA hB hC hC₂)
  rw [avg_add, avg_mul, avg_mul, avg_mul, avg_sub, hgap] at hav
  change A * cost f + (A+B-C) * (2*x) ≤ C * avg (added f g) at hav
  change C - 2*x ≤ avg (added f g)
  rcases hC.eq_or_lt with he | hp
  · linarith only [h.trans (added_ge (f := f) hg),he,hu,hx]
  apply le_of_mul_le_mul_left _ hp
  have ha := mul_le_mul_of_nonneg_left h hA
  simp only [A,B] at hav ha hC₂
  linarith only [hav,ha,hC₂]

private theorem mean_range {f : Cube n → ℝ} (hf : Boolean f) :
    0 ≤ avg f ∧ avg f ≤ 1 := by
  have h₀ := avg_mono (f := fun _ => 0) (g := f) (fun y => (hf.mem y).1)
  have h₁ := avg_mono (f := f) (g := fun _ => 1) (fun y => (hf.mem y).2)
  rw [avg_const] at h₀ h₁
  exact ⟨h₀,h₁⟩

/-- The one-variable input to the dimension induction. -/
def Scalar : Prop :=
  ∀ t x : ℝ, 0 ≤ x → x ≤ t → t+x ≤ 1 →
    2*D t ≤ D (t+x) + Real.sqrt ((D (t-x)+2*x)^2+4*x^2) - 2*x

private theorem combine (hscalar : Scalar) {f g : Cube n → ℝ} (hf : Boolean f) (hg : Boolean g)
    (hfg : avg f ≤ avg g) (h₁ : D (avg f) ≤ cost f) (h₂ : D (avg g) ≤ cost g) :
    2*D ((avg f + avg g)/2) ≤ avg (added f g) + avg (added g f) := by
  let t := (avg f + avg g)/2
  let x := (avg g - avg f)/2
  have ht : t-x = avg f := by unfold t x; ring
  have ht' : t+x = avg g := by unfold t x; ring
  have hx : 0 ≤ x := by unfold x; linarith only [hfg]
  have hfx := mean_range hf
  have hgx := mean_range hg
  have hu : 0 ≤ D (avg f) := by
    unfold D
    have h0 := hfx.1
    have h1 := sub_nonneg.mpr hfx.2
    positivity
  have hs := hscalar t x hx (by linarith only [ht,hfx.1]) (by rw [ht']; exact hgx.2)
  rw [ht,ht'] at hs
  have hd := strengthened hf hg hu hx (by unfold x; ring) h₁
  change 2 * D t ≤ _
  linarith only [hs,hd,h₂.trans (added_ge (f := g) hf)]

/-- Shifted outside boundary for every Boolean function, with shift one.
No increasing or sorted hypothesis is required. -/
theorem shifted (hscalar : Scalar) {f : Cube n → ℝ} (hf : Boolean f) :
    D (avg f) ≤ cost f := by
  induction n with
  | zero =>
    let x : Cube 0 := fun _ => false
    have he : f = fun _ => f x := funext (fun y => congrArg f (Subsingleton.elim y x))
    have h : 0 ≤ cost f :=
      (avg_const 0 0).symm.le.trans (avg_mono (nonneg hf))
    have hD : D (avg f) = 0 := by
      have hav : avg f = f x := (congrArg avg he).trans (avg_const _ _)
      rw [hav]
      rcases hf x with h | h <;> norm_num [D,h]
    rw [hD]
    exact h
  | succ n ih =>
    let f₀ := fun z => f (prepend false z)
    let f₁ := fun z => f (prepend true z)
    have b₀ : Boolean f₀ := fun z => hf (prepend false z)
    have b₁ : Boolean f₁ := fun z => hf (prepend true z)
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    rw [cost_split, Second.avg_split f]
    change 2*D ((avg f₀ + avg f₁)/2) ≤ avg (added f₀ f₁) + avg (added f₁ f₀)
    rcases le_total (avg f₀) (avg f₁) with he | he
    · exact combine hscalar b₀ b₁ he (ih b₀) (ih b₁)
    · rw [add_comm (avg f₀), add_comm (avg (added f₀ f₁))]
      exact combine hscalar b₁ b₀ he (ih b₁) (ih b₀)

end NoiseStability.Shifted
end
end


/- Module Low -/
section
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
end
end


/- Module Horizontal -/
section
/-!
# The two horizontal contributions to outside boundary

Removing the distinguished coordinate from the degree gives exactly the
degree of the corresponding section. The section has half the mass of the
whole cube. The proof treats both signs of every coordinate.
-/

noncomputable section
namespace NoiseStability.Boundary
open Compression Removal Second

variable {n : ℕ}

private theorem move_reflect (i j : Fin (n+1)) (x : Cube (n+1)) :
    move i (reflect j x) = reflect (Equiv.swap 0 i j) (move i x) := by
  funext k
  change reflect j x (Equiv.swap 0 i k) = _
  by_cases hk : k = Equiv.swap 0 i j
  · subst k
    simp [move]
  · rw [reflect_other (mt Equiv.swap_apply_eq_iff.mp hk), reflect_other hk]
    rfl

theorem degree_move (i : Fin (n+1)) (v : Cube (n+1) → ℝ) (x : Cube (n+1)) :
    degree (fun y => v (move i y)) x = degree v (move i x) := by
  change (∑ j, v (move i (reflect j x))) = _
  simp only [move_reflect]
  exact Equiv.sum_comp (Equiv.swap 0 i) (fun j => v (reflect j (move i x)))

theorem localCost_move (i : Fin (n+1)) (v : Cube (n+1) → ℝ) (b : Bool) (j : ℝ) :
    avg (localCost (fun y => v (move i y)) 0 b j) = avg (localCost v i b j) := by
  rw [← avg_move i (localCost v i b j)]
  have hc (x : Cube (n+1)) : move i x i = x 0 := by simp [move]
  congr 1
  funext x
  simp only [localCost, hor, degree_move, move_reflect, Equiv.swap_apply_left, hc]

private theorem split_at (v : Cube (n+1) → ℝ) (b : Bool) :
    avg v = (avg (fun x => v (prepend b x)) + avg (fun x => v (prepend (!b) x))) / 2 := by
  rw [avg_split]
  cases b <;> simp [add_comm]

theorem dist_slices {v : Cube (n+1) → ℝ} (hv : Boolean v) (hb : Balanced v) (b : Bool) :
    1 - avg (slice v b) = dist v 0 b ∧ avg (slice v (!b)) = dist v 0 b := by
  have e₀ (x : Cube n) :
      (if v (prepend b x) = coordinate 0 b (prepend b x) then (0 : ℝ) else 1)
        = 1 - slice v b x := by
    unfold slice
    rcases hv (prepend b x) with h | h <;> simp [coordinate, h]
  have e₁ (x : Cube n) :
      (if v (prepend (!b) x) = coordinate 0 b (prepend (!b) x) then (0 : ℝ) else 1)
        = slice v (!b) x := by
    unfold slice
    rcases hv (prepend (!b) x) with h | h <;> simp [coordinate, h]
  have hm : (avg (slice v b) + avg (slice v (!b))) / 2 = 1/2 :=
    (split_at v b).symm.trans hb
  unfold dist disagreement
  rw [split_at _ b]
  simp only [e₀, e₁]
  rw [avg_sub, avg_const]
  constructor <;> linarith only [hm]

private theorem reflect_zero (b : Bool) (x : Cube n) :
    reflect 0 (prepend b x) = prepend (!b) x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · rw [reflect_other (Fin.succ_ne_zero _)]
    simp

theorem hor_slice (v : Cube (n+1) → ℝ) (b : Bool) (x : Cube n) :
    hor v 0 (prepend b x) = degree (slice v b) x := by
  rw [hor, Shifted.degree_prepend, reflect_zero, add_sub_cancel_left]
  rfl

theorem localCost_slice (v : Cube (n+1) → ℝ) (b : Bool) (j : ℝ) :
    avg (localCost v 0 b j) =
      avg (fun x => if slice v b x = 0 then
        Real.sqrt (j + degree (slice v b) x) - Real.sqrt j else 0) / 2 := by
  rw [split_at _ b]
  simp [localCost, hor_slice, avg_const, slice]

/-- Combining the two section estimates gives the input to the quantitative
boundary theorem. The factor of two comes from averaging over the removed bit. -/
theorem horizontal
    (h₀ : ∀ {k : ℕ} {v : Cube k → ℝ}, Boolean v → 1 - avg v ≤ 1/100 →
      2*(1-avg v) + 2*min (28/100*(1-avg v)) (12/100000) ≤ boundary (1/2) v)
    (h₁ : ∀ {k : ℕ} {v : Cube k → ℝ}, Boolean v →
      D (avg v) ≤ avg (fun x => if v x = 0 then Real.sqrt (1 + degree v x) - 1 else 0)) :
    Horizontal := by
  constructor
  · intro k v hv hb i b hd
    cases k with
    | zero => exact Fin.elim0 i
    | succ m =>
      let w := fun x => v (move i x)
      have hw : Boolean w := fun x => hv _
      have bw : Balanced w := (avg_move i v).trans hb
      have he : 1 - avg (slice w b) = dist v i b :=
        (dist_slices hw bw b).1.trans (disagreement_move i v b)
      have h := h₀ (boolean_slice hw b) (he.le.trans hd)
      rw [he] at h
      rw [← localCost_move, localCost_slice]
      simp only [zero_add, Real.sqrt_zero, sub_zero]
      simp only [Real.sqrt_eq_rpow]
      unfold boundary at h
      dsimp only [w] at h
      linarith only [h]
  · intro k v hv hb i b _ _
    cases k with
    | zero => exact Fin.elim0 i
    | succ m =>
      let w := fun x => v (move i x)
      have hw : Boolean w := fun x => hv _
      have bw : Balanced w := (avg_move i v).trans hb
      have he : avg (slice w (!b)) = dist v i b :=
        (dist_slices hw bw b).2.trans (disagreement_move i v b)
      have h := h₁ (boolean_slice hw (!b))
      rw [he] at h
      rw [← localCost_move, localCost_slice, Real.sqrt_one]
      exact div_le_div_of_nonneg_right h (by norm_num)

theorem horizontal_of_shifted
    (h₀ : ∀ {k : ℕ} {v : Cube k → ℝ}, Boolean v → 1 - avg v ≤ 1/100 →
      2*(1-avg v) + 2*min (28/100*(1-avg v)) (12/100000) ≤ boundary (1/2) v)
    (h : Shifted.Scalar) : Horizontal :=
  horizontal (fun {_ _} hv hμ => h₀ hv hμ) (fun {_ _} hv => Shifted.shifted h hv)

end NoiseStability.Boundary
end
end


/- Module Main -/
section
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
end
end


/- Module Statements -/
section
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
end
end


/- Module Corollary -/
section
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
end
end
