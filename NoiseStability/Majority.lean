import NoiseStability.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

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
