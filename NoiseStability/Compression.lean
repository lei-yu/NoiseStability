import NoiseStability.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Order.MinMax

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
