import NoiseStability.Split
import NoiseStability.Second
import NoiseStability.Dictators
import NoiseStability.Compression
import Mathlib.Tactic.NormNum
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Finset.Max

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
