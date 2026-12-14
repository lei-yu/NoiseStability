import NoiseStability.Expansion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases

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
