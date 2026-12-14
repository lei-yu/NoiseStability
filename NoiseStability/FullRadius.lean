import NoiseStability.Removal

/-!
# A rational profile for the full radius in Proposition 1

The small threshold on σ permits a single explicit profile. We use
`B(t) = t(1-t)(1.61 - .75 t(1-t) + .91/(1+20t))`.  A tangent minorant
for the square of the midpoint deficit reduces the scalar comparison
to a cubic in `v = x²`. The cubic is concave on `[0,m²]`, so its two
endpoint tests suffice. The three sign checks below are exact polynomial
identities with sums of squares and nonnegative remainders.
-/

noncomputable section

namespace NoiseStability.FullRadius

open NoiseStability.Removal NoiseStability.Pair

/-- Profile divided by the mean. -/
def R (t : ℝ) : ℝ :=
  (1 - t) * (161/100 - 3/4 * t * (1-t) + (91/100) / (1+20*t))

def B (t : ℝ) : ℝ := t * R t

private lemma ratio_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    R t ≤ R s := by
  have ht0 := hs.trans hst
  have h₁ : (1-t) * ((91/100) / (1 + 20*t)) ≤ (1-s) * ((91/100) / (1 + 20*s)) := by
    refine mul_le_mul (by linarith only [hst]) ?_ (by positivity) (by linarith only [hst, ht])
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hst])
  have h₂ : -2 ≤ (1-s)^2 + t * (s+t-2) := by
    linarith only [sq_nonneg (1-s), mul_nonneg ht0 (add_nonneg hs ht0), ht]
  unfold R
  linarith only [h₁, mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hst), hst]

theorem ratio_gt_two {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/25) : 2 < R t :=
  lt_of_lt_of_le (by norm_num [R]) (ratio_le ht ht' (by norm_num))

private lemma lower (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : t * (1-t) ≤ B t := by
  unfold B R
  apply mul_le_mul_of_nonneg_left _ ht
  apply le_mul_of_one_le_right (sub_nonneg.mpr ht')
  linarith only [sq_nonneg (2*t-1), show 0 ≤ (91/100) / (1+20*t) by positivity]

private lemma slope {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    B v - B u ≤ (63/25) * (v-u) := by
  have hh := ratio_le hu huv hv
  have h := ratio_le (s := 0) le_rfl (hu.trans huv) hv
  rw [show R 0 = 63/25 by norm_num [R]] at h
  unfold B
  linarith only [mul_le_mul_of_nonneg_left hh hu,
    mul_le_mul_of_nonneg_right h (sub_nonneg.mpr huv)]

/-! ## Algebra of the divided differences -/

private def w (m : ℝ) := 1 + 20 * m
private def u (m v : ℝ) := w m ^ 2 - 400 * v
private def q (m : ℝ) := 3 * (1 - m)
private def h (m : ℝ) := 59/25 - 9/2 * m * (1-m)

private def num (m : ℝ) :=
  m * (1-m) * ((161/100 - 3/4 * m * (1-m)) * w m + 91/100)

private def J (m v : ℝ) := (h m + 3/4 * v) * u m v * w m + 1911/100

private def F (m v : ℝ) :=
  (197/200 - 499/500 * q m ^ 2 * v) * u m v * w m ^ 2 +
  (2 * (499/500) * q m * v * w m - 2 * num m) * J m v

/-- Opposite of the quadratic coefficient in the cubic F. -/
private def K (m : ℝ) :=
  -(400 * (499/500) * q m ^ 2 * w m ^ 2 +
    2 * (499/500) * q m * w m ^ 2 * (3/4 * w m ^ 2 - 400 * h m) +
    600 * num m * w m)

private lemma num_eq {m : ℝ} (hm : 0 ≤ m) : B m * w m = num m := by
  have hw : 0 < 1 + 20*m := by positivity
  unfold B R num w
  field_simp [hw.ne']
  ring

set_option maxHeartbeats 1500000 in
private lemma midpoint {m x : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) (hl : x ≤ m) :
    (B m - (B (m+x) + B (m-x))/2) * u m (x^2) * w m = x^2 * J m (x^2) := by
  have h₀ : 0 < 1 + 20*m := by positivity
  have h₁ : 0 < 1 + 20*(m+x) := by positivity
  have h₂ : 0 < 1 + 20*(m-x) := by linarith only [hl]
  have he : u m (x^2) = (1+20*(m+x)) * (1+20*(m-x)) := by unfold u w; ring
  unfold J
  rw [he]
  unfold B R h w
  field_simp [h₀.ne', h₁.ne', h₂.ne']
  ring

/-! ## Exact sign certificates for three polynomials -/

set_option maxHeartbeats 1200000 in
private lemma at_zero {m : ℝ} (hm : 0 ≤ m) : 0 ≤ F m 0 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 500000000 by norm_num)
  rw [mul_zero]
  calc
    0 ≤ (100000*m^2 + 20057*m + 957) *
        ((73484*m^4 - 110250*m^3 + 24263*m^2 + 4587*m - 580)^2 +
        (-(122236*m^3) + 120078*m^2 - 25033*m + 416)^2) +
        (10174400000*m^10 + 16440679408*m^9 + 61643023008*m^8 +
        72790407540*m^7 + 65051363240*m^6 + 44317244027*m^5 +
        13612946293*m^4 + 7331114248*m^3 + 378216814*m^2 + 101436840*m + 4950608) := by
      positivity
    _ = _ := by
      unfold F J num u h q w
      ring

set_option maxHeartbeats 1500000 in
private lemma at_end {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) : 0 ≤ F m (m^2) := by
  have h₁ : 0 ≤ 107722 - 100000*m := by linarith only [hm']
  have h₂ : 0 ≤ 476448 - 100000*m := by linarith only [hm']
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 25000000000000000000 by norm_num)
  rw [mul_zero]
  calc
    0 ≤ (107722 - 100000*m) * (476448 - 100000*m) * (100000*m + 7154) *
        ((56124*m^3 - 26781*m^2 + 538*m + 107)^2 +
        (-(28861*m^2) + 6347*m - 235)^2) +
        (96624000000000000000*m^9 + 510152060160000000000*m^8 +
        824395825196422400000*m^7 + 1109533360985583307776*m^6 +
        900619648319629434112*m^5 + 294420066401175993856*m^4 +
        147669455565600231296*m^3 + 40389273814353140864*m^2 +
        3479068820851310592*m + 144213700610401024) := by
      positivity
    _ = _ := by
      unfold F J num u h q w
      ring

set_option maxHeartbeats 800000 in
private lemma concave {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) : 0 ≤ K m := by
  have h₁ : 0 ≤ 19644 - 1000*m := by linarith only [hm']
  have h₂ := sub_nonneg.mpr hm'
  have hw : 0 ≤ w m := by unfold w; positivity
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1000000000 by norm_num)
  rw [mul_zero]
  calc
    0 ≤ w m * (1-m) * ((19644 - 1000*m) * (1000*m + 50) *
        ((3027*m - 1386)^2 + 378^2) + (162729000000*m^4 + 264643974000*m^3 +
          281644912200*m^2 + 32202256800*m + 28238064000)) := by positivity
    _ = _ := by
      unfold K num h q w
      ring

set_option maxHeartbeats 1200000 in
private lemma cubic {m v : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ m^2) : 0 ≤ F m v := by
  rcases (sq_nonneg m).eq_or_lt with he | hp
  · have hh : v = 0 := le_antisymm (hv'.trans he.ge) hv
    rw [hh]
    exact at_zero hm
  apply le_of_mul_le_mul_left _ hp
  rw [mul_zero]
  have h₀ := at_zero hm
  have h₁ := at_end hm hm'
  have h₂ := concave hm hm'
  have hq : 0 ≤ q m := by unfold q; linarith only [hm']
  have hvv := sub_nonneg.mpr hv'
  calc
    0 ≤ (m^2-v) * F m 0 + v * F m (m^2) +
        m^2*v*(m^2-v)*(K m + 600*(499/500)*q m*w m^2*(m^2+v)) := by positivity
    _ = _ := by
      unfold K F J u
      ring

/-! ## Comparison and the strict result -/

set_option maxHeartbeats 1000000 in
private lemma deficit {σ m x : ℝ} (hσ' : σ ≤ 1/800)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hx : 0 ≤ x) (hl : x ≤ m) :
    B m ^ 2 + σ * (B m - (B (m+x) + B (m-x))/2)^2 ≤
      ((B (m+x) + B (m-x))/2)^2 + (197/200) * x^2 := by
  let A := (B (m+x) + B (m-x))/2
  let v := x^2
  have hv : 0 ≤ v := sq_nonneg x
  have hv' : v ≤ m^2 := by dsimp only [v]; nlinarith only [hx, hl]
  have hu : 0 < u m v := by unfold u w; linarith only [hm, hv']
  have hw : 0 < w m := by unfold w; positivity
  have hd : (B m-A) * u m v * w m = v * J m v := midpoint hm hx hl
  have hprod : v * F m v = ((197/200 - 499/500 * q m ^ 2 * v)*v +
      (2*(499/500)*q m*v - 2*B m)*(B m-A))*u m v*w m^2 := by
    unfold F
    rw [← num_eq hm]
    calc
      _ = (197/200 - 499/500*q m^2*v)*v*u m v*w m^2 +
          (2*(499/500)*q m*v - 2*B m)*w m*(v * J m v) := by ring
      _ = _ := by rw [← hd]; ring
  have htest := mul_nonneg hv (cubic hm hm' hv hv')
  rw [hprod] at htest
  have ht := nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left htest (sq_pos_of_pos hw)) hu
  change B m ^ 2 + σ * (B m - A)^2 ≤ A^2 + (197/200)*v
  linarith only [ht, sq_nonneg (B m - A - q m*v),
    mul_nonneg (show 0 ≤ 1 - σ - 499/500 by linarith only [hσ']) (sq_nonneg (B m - A))]

private lemma comparison {σ m x : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 1/800)
    (hx : 0 ≤ x) (hl : x ≤ m) (hr : x ≤ 1 - m) :
    B m ^ 2 + σ * (B m - (B (m+x) + B (m-x))/2)^2 ≤
      ((B (m+x) + B (m-x))/2)^2 + (x - σ*(B (m+x) - B (m-x)))^2 := by
  have hslope := slope (sub_nonneg.mpr hl) (show m-x ≤ m+x by linarith only [hx])
    (show m+x ≤ 1 by linarith only [hr])
  have hgap : (993/1000) * x ≤ x - σ * (B (m+x) - B (m-x)) := by
    linarith only [mul_le_mul_of_nonneg_left hslope hσ, mul_le_mul_of_nonneg_right hσ' hx, hx]
  have hsq := mul_self_le_mul_self (show 0 ≤ (993/1000)*x by positivity) hgap
  have hh := deficit hσ' (hx.trans hl) (by linarith only [hr, hx]) hx hl
  linarith only [hh, hsq, sq_nonneg x]

theorem profile {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 1/800) : Refined σ B where
  zero := by norm_num [B]
  one := by norm_num [B, R]
  center := by norm_num [B, R]
  lower := lower
  comparison := fun _ _ hx hl hr => comparison hσ hσ' hx hl hr

/-- Proposition 1 at the full stated disagreement radius. -/
theorem near_dictator_full {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hs : Real.sqrt (1 - ρ ^ 2) ≤ 1 / 400)
    {f : Cube n → ℝ} (hf : Boolean f) (hb : Balanced f) (i : Fin n) (b : Bool)
    (hd : 0 < disagreement f (coordinate i b))
    (hd' : disagreement f (coordinate i b) ≤ 1 / 25) :
    benchmark ρ < half ρ f := by
  let p := (1 - ρ) / 2
  have hp : 0 < p := by dsimp only [p]; linarith only [hρ']
  have hp' : p < 1 := by dsimp only [p]; linarith only [hρ]
  have hσ : 0 < sigma p := Real.sqrt_pos.2 (mul_pos hp (sub_pos.mpr hp'))
  have he : 1 - ρ ^ 2 = (2 * sigma p) ^ 2 := by
    rw [mul_pow, show sigma p ^ 2 = p * (1 - p) from
      Real.sq_sqrt (mul_nonneg hp.le (sub_nonneg.mpr hp'.le))]
    dsimp only [p]
    ring
  have hσ' : sigma p ≤ 1 / 800 := by
    rw [he, Real.sqrt_sq (by positivity)] at hs
    linarith only [hs]
  refine near_dictator_rho (cap := 1 / 25) hρ hρ' hs (profile hσ.le hσ') ?_ hf hb i b hd hd'
  intro t ht ht'
  rw [mul_comm 2 t]
  exact mul_lt_mul_of_pos_left (ratio_gt_two ht.le ht') ht

end NoiseStability.FullRadius
