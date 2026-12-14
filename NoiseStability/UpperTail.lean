import NoiseStability.Removal

/-!
# The upper-tail removal profile

Lemma 3 of Section 6.2. The only extra hypothesis on a finite nonnegative
family of weights and parameters is the one-dimensional test in the paper.
The proof bounds both divided differences without ever dividing by the
half-difference of the section means.
-/

noncomputable section

namespace NoiseStability.UpperTail

open NoiseStability.Pair NoiseStability.Removal

variable {ι : Type*} [Fintype ι] {n : ℕ}

def atom (k t : ℝ) := t * (1 - t) / (1 + k * t)
def ratio (k t : ℝ) := (1 - t) / (1 + k * t)
def curve (k t : ℝ) := (1 + k) / ((1 + k*t) * (1 + 2*k*t))
def slope (k t : ℝ) := (1 - 2*t) / (1 + 2*k*t)

def B (c k : ι → ℝ) (m : ℝ) := ∑ i, c i * atom (k i) m
def R (c k : ι → ℝ) (m : ℝ) := ∑ i, c i * ratio (k i) m
def A₀ (c k : ι → ℝ) (m : ℝ) := ∑ i, c i * (m * curve (k i) m)
def J (c k : ι → ℝ) (m : ℝ) := ∑ i, c i * slope (k i) m

/-- The scalar hypothesis in Lemma 3. -/
def Test (σ : ℝ) (c k : ι → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 →
    Real.sqrt (2 * R c k t * A₀ c k t) + 2 * σ * J c k t ≤ 1

theorem B_eq (c k : ι → ℝ) (t : ℝ) : B c k t = t * R c k t := by
  unfold B R
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold atom ratio
  ring

private lemma denominators {k m x t : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x)
    (hl : x ≤ m) (ht : t ≤ m) :
    1 + 2*k*t ≤ (1 + k*(m+x)) * (1 + k*(m-x)) := by
  linarith only [mul_nonneg hk (sub_nonneg.mpr ht),
    mul_nonneg (sq_nonneg k) (mul_nonneg (add_nonneg (hx.trans hl) hx) (sub_nonneg.mpr hl))]

private lemma atom_le {k m t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hle : t ≤ m) (he : m*(1-m) = t*(1-t)) : atom k m ≤ t * ratio k t := by
  unfold atom ratio
  rw [he, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg ht (by linarith only [ht']))
    (by positivity) (by linarith only [mul_le_mul_of_nonneg_left hle hk])

set_option maxHeartbeats 800000 in
private lemma atom_gap {k m x t : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x)
    (hl : x ≤ m) (ht : 0 ≤ t) (hle : t ≤ m) :
    atom k m - (atom k (m+x) + atom k (m-x))/2 ≤ x^2 * curve k t := by
  have hm := hx.trans hl
  have h₀ : 0 < 1 + k*m := by positivity
  have h₁ : 0 < 1 + k*(m+x) := by positivity
  have h₂ : 0 < 1 + k*(m-x) := by
    have hn := sub_nonneg.mpr hl
    positivity
  calc
    _ = x^2 * ((1+k) / ((1+k*m) * ((1+k*(m+x)) * (1+k*(m-x))))) := by
      unfold atom
      field_simp [h₀.ne', h₁.ne', h₂.ne']
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      unfold curve
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul (by linarith only [mul_le_mul_of_nonneg_left hle hk])
        (denominators hk hx hl hle) (by positivity) h₀.le

set_option maxHeartbeats 600000 in
private lemma atom_slope {k m x t : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x)
    (hl : x ≤ m) (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hle : t ≤ m) :
    atom k (m+x) - atom k (m-x) ≤ 2*x*slope k t := by
  have hm := hx.trans hl
  have h₁ : 0 < 1 + k*(m+x) := by positivity
  have h₂ : 0 < 1 + k*(m-x) := by
    have hn := sub_nonneg.mpr hl
    positivity
  calc
    _ = 2*x * ((1-2*m-k*(m^2-x^2)) / ((1+k*(m+x)) * (1+k*(m-x)))) := by
      unfold atom
      field_simp [h₁.ne', h₂.ne']
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold slope
      have hnum : 1-2*m-k*(m^2-x^2) ≤ 1-2*t := by
        linarith only [hle, mul_nonneg hk (mul_nonneg (add_nonneg hm hx) (sub_nonneg.mpr hl))]
      exact (div_le_div_of_nonneg_right hnum (mul_pos h₁ h₂).le).trans
        (div_le_div_of_nonneg_left (by linarith only [ht']) (by positivity)
          (denominators hk hx hl hle))

variable {c k : ι → ℝ}

private lemma B_nonneg (hc : ∀ i, 0 ≤ c i) (hk : ∀ i, 0 ≤ k i)
    {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) : 0 ≤ B c k m := by
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (hc i)
  unfold atom
  have h := hk i
  have hn := sub_nonneg.mpr hm'
  positivity

private theorem gap_bound (hc : ∀ i, 0 ≤ c i) (hk : ∀ i, 0 ≤ k i)
    {m x t : ℝ} (hx : 0 ≤ x) (hl : x ≤ m) (hm' : m ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hle : t ≤ m) (he : m*(1-m) = t*(1-t)) :
    2 * B c k m * (B c k m - (B c k (m+x) + B c k (m-x))/2) ≤
      x^2 * (2 * R c k t * A₀ c k t) := by
  let C := ∑ i, c i * curve (k i) t
  have hC : 0 ≤ C := by
    apply Finset.sum_nonneg
    intro i _
    have hh := hk i
    apply mul_nonneg (hc i)
    unfold curve
    positivity
  have hA : A₀ c k t = t * C := by
    unfold A₀ C
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h₁ : B c k m ≤ t * R c k t := by
    unfold B R
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact (mul_le_mul_of_nonneg_left (atom_le (hk i) ht ht' hle he) (hc i)).trans_eq
      (by ring)
  have h₂ : B c k m - (B c k (m+x) + B c k (m-x))/2 ≤ x^2 * C := by
    unfold B C
    rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left (atom_gap (hk i) hx hl ht hle) (hc i)]
  have hB := B_nonneg hc hk (hx.trans hl) hm'
  calc
    _ ≤ 2 * B c k m * (x^2*C) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ ≤ 2 * (t*R c k t) * (x^2*C) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (by positivity)
    _ = _ := by rw [hA]; ring

private theorem slope_bound (hc : ∀ i, 0 ≤ c i) (hk : ∀ i, 0 ≤ k i)
    {m x t : ℝ} (hx : 0 ≤ x) (hl : x ≤ m)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hle : t ≤ m) :
    B c k (m+x) - B c k (m-x) ≤ 2*x*J c k t := by
  unfold B J
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (atom_slope (hk i) hx hl ht ht' hle) (hc i)]

theorem comparison {σ : ℝ} (hσ : 0 ≤ σ)
    (hc : ∀ i, 0 ≤ c i) (hk : ∀ i, 0 ≤ k i) (h : Test σ c k)
    {m x : ℝ} (hx : 0 ≤ x) (hl : x ≤ m) (hr : x ≤ 1-m) :
    2 * B c k m * (B c k m - (B c k (m+x) + B c k (m-x))/2) ≤
      (x - σ * (B c k (m+x) - B c k (m-x)))^2 := by
  let t := min m (1-m)
  have ht : 0 ≤ t := le_min (hx.trans hl) (hx.trans hr)
  have ht' : t ≤ 1/2 := by
    rcases le_total m (1-m) with hm | hm
    · exact (min_le_left _ _).trans (by linarith only [hm])
    · exact (min_le_right _ _).trans (by linarith only [hm])
  have he : m*(1-m) = t*(1-t) := by
    unfold t
    rcases le_total m (1-m) with hm | hm
    · rw [min_eq_left hm]
    · rw [min_eq_right hm]; ring
  have hle : t ≤ m := min_le_left _ _
  have hg := gap_bound hc hk hx hl (by linarith only [hx, hr]) ht ht' hle he
  have hs := slope_bound hc hk hx hl ht ht' hle
  have htest := h t ht ht'
  have hne : 0 ≤ 2 * R c k t * A₀ c k t := by
    have hR : 0 ≤ R c k t := by
      apply Finset.sum_nonneg
      intro i _
      have hh := hk i
      have ht1 : 0 ≤ 1-t := by linarith only [ht']
      apply mul_nonneg (hc i)
      unfold ratio
      positivity
    have hA : 0 ≤ A₀ c k t := by
      apply Finset.sum_nonneg
      intro i _
      have hh := hk i
      apply mul_nonneg (hc i)
      unfold curve
      positivity
    positivity
  have hh : x * Real.sqrt (2 * R c k t * A₀ c k t) ≤
      x - σ * (B c k (m+x) - B c k (m-x)) := by
    linarith only [mul_le_mul_of_nonneg_left htest hx, mul_le_mul_of_nonneg_left hs hσ]
  have hsq := pow_le_pow_left₀ (show 0 ≤ x * Real.sqrt (2 * R c k t * A₀ c k t) by positivity) hh 2
  rw [mul_pow, Real.sq_sqrt hne] at hsq
  exact hg.trans hsq

/-! ## Induction on the cube -/

private theorem step {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hσ : 0 < sigma p) (hσ' : sigma p ≤ 34/100)
    (hc : ∀ i, 0 ≤ c i) (hk : ∀ i, 0 ≤ k i) (h : Test (sigma p) c k)
    {f : Cube (n+1) → ℝ} (hf : Boolean f) (b : Bool)
    (hord : avg (slice f (!b)) ≤ avg (slice f b))
    (ih : ∀ g : Cube n → ℝ, Boolean g → B c k (avg g) ≤ Y p g) :
    B c k (avg f) ≤ Y p f := by
  let g := slice f b
  let l := slice f (!b)
  let x := (avg g - avg l) / 2
  let m := avg f
  have hg : Boolean g := boolean_slice hf b
  have hl : Boolean l := boolean_slice hf (!b)
  have hmean : m = (avg g + avg l) / 2 := by
    dsimp only [m, g, l]
    cases b
    · exact mean_slice f
    · rw [mean_slice f]
      simp only [Bool.not_true]
      ring
  have hplus : m + x = avg g := by dsimp only [x]; linarith only [hmean]
  have hminus : m - x = avg l := by dsimp only [x]; linarith only [hmean]
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hord) (by norm_num)
  have hgu := mean_unit hg
  have hlu := mean_unit hl
  have hx₁ : x ≤ m := by linarith only [hminus, hlu.1]
  have hx₂ : x ≤ 1 - m := by linarith only [hplus, hgu.2]
  have ha := comparison hσ.le hc hk h hx hx₁ hx₂
  rw [hplus, hminus] at ha
  have hm := normalized_mix hp hp' hσ hf b
  refine upper_tail_step hσ.le hσ' (B_nonneg hc hk hgu.1 hgu.2)
    (B_nonneg hc hk hlu.1 hlu.2) (ih g hg) (ih l hl) hm.1 ?_ ha
  have hm' : ((Y p g + Y p l)/2)^2 + (x - sigma p * (Y p g - Y p l))^2 ≤
      Y p f ^ 2 + sigma p * (Y p f - (Y p g + Y p l)/2)^2 := hm.2
  linarith only [hm', mul_nonneg (show 0 ≤ 1 - sigma p by linarith only [hσ'])
    (sq_nonneg (Y p f - (Y p g + Y p l)/2))]

theorem normalized {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hσ : 0 < sigma p) (hσ' : sigma p ≤ 34/100)
    (hc : ∀ i, 0 ≤ c i) (hk : ∀ i, 0 ≤ k i) (h : Test (sigma p) c k)
    {f : Cube n → ℝ} (hf : Boolean f) : B c k (avg f) ≤ Y p f := by
  induction n with
  | zero =>
    let x : Cube 0 := fun _ => false
    have he : avg f = f x := by
      have hc' : f = fun _ => f x := funext (fun y => congrArg f (Subsingleton.elim y x))
      exact (congrArg avg hc').trans (avg_const _ _)
    have hb : B c k (avg f) = 0 := by
      rw [he]
      rcases hf x with hh | hh <;> simp [hh, B, atom]
    rw [hb]
    unfold Y avg
    refine div_nonneg (div_nonneg (Finset.sum_nonneg ?_) (card_pos 0).le) (by positivity)
    intro y _
    have hy := noise_mem (ρ := 1 - 2*p) (by linarith only [hp']) (by linarith only [hp]) hf.mem y
    exact H_nonneg hy.1 hy.2
  | succ j ih =>
    have ih' : ∀ g : Cube j → ℝ, Boolean g → B c k (avg g) ≤ Y p g :=
      fun g hg => by apply ih; exact hg
    rcases le_total (avg (slice f false)) (avg (slice f true)) with ho | ho
    · exact step hp hp' hσ hσ' hc hk h hf true ho ih'
    · exact step hp hp' hσ hσ' hc hk h hf false ho ih'

/-- Lemma 3. The scalar test implies the unscaled removal estimate for
every dimension, without hypotheses on monotonicity or balance. -/
theorem upper_tail {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hσ : 0 < sigma p) (hσ' : sigma p ≤ 34/100)
    (hc : ∀ i, 0 ≤ c i) (hk : ∀ i, 0 ≤ k i) (h : Test (sigma p) c k)
    {f : Cube n → ℝ} (hf : Boolean f) :
    sigma p * B c k (avg f) ≤ avg (fun x =>
      Real.sqrt (1 - noise (1 - 2 * p) f x) - (1 - noise (1 - 2 * p) f x)) := by
  have ht := mul_le_mul_of_nonneg_left (normalized hp hp' hσ hσ' hc hk h hf)
    (show 0 ≤ 2 * sigma p by positivity)
  rw [← avg_H hσ] at ht
  unfold H at ht
  rw [avg_mul] at ht
  linarith only [ht]

/-! ## The two medium profiles used in Section 4

The two zero entries in each of the original five-entry lists are omitted.
We index the three surviving entries and one zero by pairs of bits.
-/

private def triple (a b d : ℝ) (i : Bool × Bool) : ℝ :=
  if i.1 then (if i.2 then d else b) else (if i.2 then a else 0)

def params := triple 0 18 40
def first := triple (1120/1000) (222/1000) (109/1000)
def second := triple (1060/1000) (75/1000) (166/1000)

lemma params_nonneg (i : Bool × Bool) : 0 ≤ params i := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [params, triple]

lemma first_nonneg (i : Bool × Bool) : 0 ≤ first i := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [first, triple]

lemma second_nonneg (i : Bool × Bool) : 0 ≤ second i := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [second, triple]

private lemma test_of_square {σ s : ℝ} (hs : 0 ≤ s) (hσ : σ ≤ s)
    (hc : ∀ i, 0 ≤ c i) (hk : ∀ i, 0 ≤ k i) (hsum : 2*s*(∑ i, c i) ≤ 1)
    (hsq : ∀ t, 0 ≤ t → t ≤ 1/2 →
      0 ≤ (1 - 2*s*J c k t)^2 - 2*R c k t*A₀ c k t) : Test σ c k := by
  intro t ht ht'
  have hJ : 0 ≤ J c k t := by
    apply Finset.sum_nonneg
    intro i _
    have hi := hk i
    apply mul_nonneg (hc i)
    unfold slope
    exact div_nonneg (by linarith only [ht']) (by positivity)
  have hJ' : J c k t ≤ ∑ i, c i := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_of_le_one_right (hc i)
    have hi := hk i
    unfold slope
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [ht, mul_nonneg hi ht])
  have hu := (mul_le_mul_of_nonneg_left hJ' (show 0 ≤ 2*s by positivity)).trans hsum
  have hr := Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr hu, sub_nonneg.mp (hsq t ht ht')⟩
  linarith only [hr, mul_le_mul_of_nonneg_right hσ hJ]

set_option maxHeartbeats 3000000 in
theorem test_first {σ : ℝ} (hσ : σ ≤ 215/1000) : Test σ first params := by
  apply test_of_square (by norm_num) hσ first_nonneg params_nonneg
  · norm_num [first, triple, Fintype.sum_prod_type, Fintype.sum_bool]
  intro t ht _
  apply le_of_mul_le_mul_left _
    (show 0 < 10000000000*(1+18*t)^2*(1+36*t)^2*(1+40*t)^2*(1+80*t)^2 by positivity)
  rw [mul_zero]
  calc
    0 ≤ 147000000000000000*t^6*(1000*t^2-93*t-7)^2 + 170000000000*t^3*(1000*t-22)^2 +
        (765542051119104000000*t^10 + 104836779317329920000*t^9 +
        6487086498684518400*t^8 + 197295268634481438720*t^7 + 15724671632559101184*t^6 +
        8022577454140544*t^5 + 92613466124816*t^4 + 148283316314688*t^3 +
        16580401679144*t^2 + 271008182280*t + 1414286449) := by positivity
    _ = _ := by
      norm_num [J, R, A₀, first, params, triple, ratio, slope, curve,
        Fintype.sum_prod_type, Fintype.sum_bool]
      field_simp
      ring

set_option maxHeartbeats 3000000 in
theorem test_second {σ : ℝ} (hσ : σ ≤ 270/1000) : Test σ second params := by
  apply test_of_square (by norm_num) hσ second_nonneg params_nonneg
  · norm_num [second, triple, Fintype.sum_prod_type, Fintype.sum_bool]
  intro t ht _
  apply le_of_mul_le_mul_left _
    (show 0 < 2500000000*(1+18*t)^2*(1+36*t)^2*(1+40*t)^2*(1+80*t)^2 by positivity)
  rw [mul_zero]
  calc
    0 ≤ 38000000000000000*t^6*(1000*t^2-54*t-8)^2 + 1200000000*t^2*(1000*t-7)^2 +
        (244367645802496000000*t^10 + 14235422093475840000*t^9 +
        65506831442478694400*t^8 + 23104290924257771520*t^7 + 3955879290474737664*t^6 +
        198329499001305600*t^5 + 17861148196624*t^4 + 798143774752*t^3 +
        908470689616*t^2 + 31465762536*t + 221206129) := by positivity
    _ = _ := by
      norm_num [J, R, A₀, second, params, triple, ratio, slope, curve,
        Fintype.sum_prod_type, Fintype.sum_bool]
      field_simp
      ring


theorem ratio_decreasing (hc : ∀ i, 0 ≤ c i) (hk : ∀ i, 0 ≤ k i)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    R c k t ≤ R c k s := by
  have ht0 := hs.trans hst
  apply Finset.sum_le_sum
  intro i _
  have hi := hk i
  apply mul_le_mul_of_nonneg_left _ (hc i)
  unfold ratio
  exact (div_le_div_of_nonneg_right (show 1-t ≤ 1-s by linarith only [hst])
    (by positivity)).trans (div_le_div_of_nonneg_left (by linarith only [hst, ht])
      (by positivity) (by linarith only [mul_le_mul_of_nonneg_left hst hi]))

theorem first_endpoint : 127/100 < R first params (1/500) := by
  norm_num [R, first, params, ratio, triple, Fintype.sum_prod_type, Fintype.sum_bool]

theorem second_endpoint : 127/100 < R second params (1/500) := by
  norm_num [R, second, params, ratio, triple, Fintype.sum_prod_type, Fintype.sum_bool]

/-- Section 4, upper tail in interval J. The second profile in fact gives
the conclusion all the way to σ = 0.27. -/
theorem half_ge {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hσ : 0 < sigma p) (hσ' : sigma p ≤ 270/1000)
    {f : Cube n → ℝ} (hf : Boolean f) (hm : 998/1000 ≤ avg f) :
    avg f + 127/100 * sigma p * (1-avg f) ≤ half (1-2*p) f := by
  have hu : 0 ≤ 1 - avg f := sub_nonneg.mpr (mean_unit hf).2
  have hu' : 1 - avg f ≤ 1/500 := by linarith only [hm]
  have hR := second_endpoint.le.trans
    (ratio_decreasing second_nonneg params_nonneg hu hu' (by norm_num))
  have hg : Boolean (fun x => 1 - f x) := by
    intro x
    rcases hf x with hh | hh <;> simp [hh]
  have hz := upper_tail hp hp' hσ (by linarith only [hσ']) second_nonneg params_nonneg
    (test_second hσ') hg
  simp only [noise_compl, sub_sub_cancel] at hz
  rw [B_eq, avg_sub, avg_const, avg_sub, avg_noise] at hz
  unfold half score
  linarith only [hz, mul_le_mul_of_nonneg_left hR (mul_nonneg hσ.le hu)]

/-- The preceding estimate expressed in the paper's correlation variable. -/
theorem half_ge_rho {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hs : Real.sqrt (1 - ρ ^ 2) ≤ 54/100)
    {f : Cube n → ℝ} (hf : Boolean f) (hm : 998/1000 ≤ avg f) :
    avg f + 127/100 * (Real.sqrt (1-ρ^2)/2) * (1-avg f) ≤ half ρ f := by
  let p := (1-ρ)/2
  have hp : 0 < p := by unfold p; linarith only [hρ']
  have hp' : p < 1 := by unfold p; linarith only [hρ]
  have hσ : 0 < sigma p := Real.sqrt_pos.2 (mul_pos hp (sub_pos.mpr hp'))
  have he : 1 - ρ ^ 2 = (2 * sigma p) ^ 2 := by
    rw [mul_pow, show sigma p ^ 2 = p * (1-p) from
      Real.sq_sqrt (mul_nonneg hp.le (sub_nonneg.mpr hp'.le))]
    unfold p
    ring
  rw [he, Real.sqrt_sq (by positivity)] at hs ⊢
  have h := half_ge hp.le hp'.le hσ (by linarith only [hs]) hf hm
  rw [show 1 - 2*p = ρ by unfold p; ring] at h
  linarith only [h]

end NoiseStability.UpperTail
