import NoiseStability.Shifted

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
