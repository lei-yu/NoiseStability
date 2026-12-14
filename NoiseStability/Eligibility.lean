import NoiseStability.Bridge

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
