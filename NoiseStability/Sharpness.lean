import NoiseStability.Expansion
import NoiseStability.Majority
import NoiseStability.Dictators
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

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
