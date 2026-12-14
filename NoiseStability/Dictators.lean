import NoiseStability.Basic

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
