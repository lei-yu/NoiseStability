import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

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
