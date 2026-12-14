import NoiseStability.Boundary
import NoiseStability.Second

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
