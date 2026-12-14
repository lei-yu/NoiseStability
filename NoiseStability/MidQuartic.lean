import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Section 4.1, the quartic lower bound on the cost of mixing

`mid_quartic` proves the displayed gain inequality for any of the five
coefficient rows of the manuscript. `exists_mid_quartic` supplies a single
row for all section pairs at the given correlation.

We compare the residual at v with v³ times its value at 1. This eliminates
the cubic term directly and treats v = 0 without a limiting argument.
-/

noncomputable section
namespace NoiseStability.MidQuartic

set_option maxHeartbeats 1500000

def H (ρ y z : ℝ) : ℝ :=
  (Real.sqrt (y^2 + z^2 + 2*ρ*y*z) + Real.sqrt (y^2 + z^2 - 2*ρ*y*z)) / 2

def height (ρ : ℝ) : ℝ := Real.sqrt (1 + Real.sqrt (1-ρ^2)) - 1

/-- For h = height ρ this is (1-ρ²)/2. -/
def p (h : ℝ) : ℝ := (h*(2+h))^2 / 2

/-- Both choices at every common endpoint are permitted. -/
def Row (h c e : ℝ) : Prop :=
  (1845/10000 ≤ h ∧ h ≤ 198/1000 ∧ c = p h ∧ e = 64/1000) ∨
  (198/1000 ≤ h ∧ h ≤ 266/1000 ∧ c = p h ∧ e = 72/1000) ∨
  (266/1000 ≤ h ∧ h ≤ 358/1000 ∧ c = p h ∧ e = h-c) ∨
  (358/1000 ≤ h ∧ h ≤ 360/1000 ∧ c = h-18/10000 ∧ e = h-c) ∨
  (360/1000 ≤ h ∧ h ≤ 3661/10000 ∧ c = h-1/100000 ∧ e = h-c)

structure Conditions (h c e : ℝ) : Prop where
  c_nonneg : 0 ≤ c
  e_nonneg : 0 ≤ e
  sum_le : c + e ≤ h
  lin : c ≤ p h
  quad : 5*c^2 - 2*c + 2*e ≤ 0
  either : 1/6 ≤ c ∨ 1/36 ≤ e

theorem height_eq {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    2 * p (height ρ) = 1-ρ^2 ∧ 0 ≤ height ρ := by
  have h0 : 0 ≤ 1 - ρ^2 := by nlinarith
  have h1 := Real.sq_sqrt h0
  have h2 := Real.sq_sqrt (show 0 ≤ 1 + Real.sqrt (1-ρ^2) by positivity)
  have hs : height ρ * (2+height ρ) = Real.sqrt (1-ρ^2) := by
    unfold height
    linarith only [h2]
  constructor
  · unfold p
    rw [hs,h1]
    ring
  · unfold height
    have hr := Real.sqrt_le_sqrt (show 1 ≤ 1 + Real.sqrt (1-ρ^2) from
      le_add_of_nonneg_right (Real.sqrt_nonneg _))
    rw [Real.sqrt_one] at hr
    exact sub_nonneg.mpr hr

theorem p_mono {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : p x ≤ p y := by
  have hxy := mul_le_mul hy (show 2+x ≤ 2+y by linarith) (by positivity : 0 ≤ 2+x)
    (hx.trans hy)
  unfold p
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hxy 2) (by norm_num)

/-- A secant lower bound for the polynomial p. -/
theorem slope {x y d : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hd : d ≤ x * (2+x) * (2+2*x)) :
    d * (y-x) ≤ p y - p x := by
  have h₁ := mul_le_mul hxy (show 2+x ≤ 2+y by linarith) (by positivity : 0 ≤ 2+x)
    (hx.trans hxy)
  have h₂ : x*(2+x) ≤ (x*(2+x) + y*(2+y))/2 := by linarith
  have h₃ : 2+2*x ≤ 2+x+y := by linarith
  have h₄ : 0 ≤ (x*(2+x) + y*(2+y))/2 :=
    le_trans (by positivity : 0 ≤ x*(2+x)) h₂
  have h₅ := hd.trans (mul_le_mul h₂ h₃ (by positivity) h₄)
  convert mul_le_mul_of_nonneg_right h₅ (sub_nonneg.mpr hxy) using 1
  unfold p
  ring

theorem margin_decreasing {x y : ℝ} (hx : 198/1000 ≤ x) (hxy : x ≤ y) :
    y - p y ≤ x - p x := by
  have h0 : 0 ≤ x := by linarith
  have ha : (198:ℝ)/1000*(2+198/1000) ≤ x*(2+x) :=
    mul_le_mul hx (by linarith) (by norm_num) h0
  have hb : (198:ℝ)/1000*(2+198/1000)*(2+2*(198/1000)) ≤ x*(2+x)*(2+2*x) :=
    mul_le_mul ha (by linarith) (by norm_num) (by positivity)
  have ht := slope h0 hxy (show 1 ≤ x*(2+x)*(2+2*x) by linarith)
  linarith only [ht]

theorem row_exists {h : ℝ} (hl : 1845/10000 ≤ h) (hu : h ≤ 3661/10000) :
    ∃ c e, Row h c e := by
  rcases le_total h (198/1000) with h₁|h₁
  · exact ⟨_,_,Or.inl ⟨hl,h₁,rfl,rfl⟩⟩
  rcases le_total h (266/1000) with h₂|h₂
  · exact ⟨_,_,Or.inr (Or.inl ⟨h₁,h₂,rfl,rfl⟩)⟩
  rcases le_total h (358/1000) with h₃|h₃
  · exact ⟨_,_,Or.inr (Or.inr (Or.inl ⟨h₂,h₃,rfl,rfl⟩))⟩
  rcases le_total h (360/1000) with h₄|h₄
  · exact ⟨_,_,Or.inr (Or.inr (Or.inr (Or.inl ⟨h₃,h₄,rfl,rfl⟩)))⟩
  · exact ⟨_,_,Or.inr (Or.inr (Or.inr (Or.inr ⟨h₄,hu,rfl,rfl⟩)))⟩

theorem height_range {ρ : ℝ} (hl : 1/2 ≤ ρ) (hu : ρ ≤ 183/200) :
    1845/10000 ≤ height ρ ∧ height ρ ≤ 3661/10000 := by
  obtain ⟨he,h0⟩ := height_eq (by linarith : 0 ≤ ρ) (by linarith : ρ ≤ 1)
  constructor
  · by_contra! h
    have h₁ := p_mono h0 h.le
    have h₂ : p (1845/10000) < (1-(183/200)^2)/2 := by norm_num [p]
    have hprod := mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ 183/200 + ρ by linarith)
    linarith only [he,h₁,h₂,hprod]
  · by_contra! h
    have h₁ := p_mono (by norm_num : (0:ℝ) ≤ 3661/10000) h.le
    have h₂ : (1-(1/2)^2)/2 < p (3661/10000) := by norm_num [p]
    have hprod := mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ ρ + 1/2 by linarith)
    linarith only [he,h₁,h₂,hprod]

private theorem final_rows {h e : ℝ} (hl : 358/1000 ≤ h) (hu : h ≤ 3661/10000)
    (he : 0 ≤ e) (he' : e ≤ 18/10000) (hp : h - p h ≤ e) :
    Conditions h (h-e) e := by
  have hc : 35/100 ≤ h-e := by linarith
  have hc' : h-e ≤ 367/1000 := by linarith
  refine ⟨by linarith, he, by linarith, by linarith, ?_, Or.inl (by linarith)⟩
  have hsq := mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hc)
  linarith only [hc,hc',he',hsq]

theorem row_conditions {h c e : ℝ} (hr : Row h c e) : Conditions h c e := by
  rcases hr with ⟨hl,hu,rfl,rfl⟩ | ⟨hl,hu,rfl,rfl⟩ | ⟨hl,hu,rfl,rfl⟩ |
    ⟨hl,hu,rfl,rfl⟩ | ⟨hl,hu,rfl,rfl⟩
  · have h₁ : 812/10000 ≤ p h :=
      le_trans (by norm_num [p]) (p_mono (by norm_num : (0:ℝ) ≤ 1845/10000) hl)
    have h₂ : p h ≤ 948/10000 :=
      le_trans (p_mono (by linarith) hu) (by norm_num [p])
    refine ⟨by linarith, by norm_num, by linarith, le_rfl, ?_, Or.inr (by norm_num)⟩
    linarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  · have h₁ : 947/10000 ≤ p h :=
      le_trans (by norm_num [p]) (p_mono (by norm_num : (0:ℝ) ≤ 198/1000) hl)
    have h₂ : p h ≤ 182/1000 :=
      le_trans (p_mono (by linarith) hu) (by norm_num [p])
    have hm := margin_decreasing hl hu
    have ht : 72/1000 ≤ 266/1000 - p (266/1000) := by norm_num [p]
    refine ⟨by linarith, by norm_num, by linarith, le_rfl, ?_, Or.inr (by norm_num)⟩
    linarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  · have h₁ : 181/1000 ≤ p h :=
      le_trans (by norm_num [p]) (p_mono (by norm_num : (0:ℝ) ≤ 266/1000) hl)
    have h₂ : p h ≤ 357/1000 :=
      le_trans (p_mono (by linarith) hu) (by norm_num [p])
    have hm := margin_decreasing (by linarith : 198/1000 ≤ h) hu
    have ht : 0 ≤ 358/1000 - p (358/1000) := by norm_num [p]
    have hs := slope (by norm_num : (0:ℝ) ≤ 266/1000) hl
      (show 3/2 ≤ (266/1000:ℝ)*(2+266/1000)*(2+2*(266/1000)) by norm_num)
    have hp : 181/1000 ≤ p (266/1000) := by norm_num [p]
    refine ⟨by linarith, by linarith, by linarith, le_rfl, ?_, Or.inl (by linarith)⟩
    linarith only [h₁,h₂,hs,hp,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  · have hm := margin_decreasing (by norm_num : (198:ℝ)/1000 ≤ 358/1000) hl
    have ht : 358/1000 - p (358/1000) ≤ 18/10000 := by norm_num [p]
    rw [show h-(h-18/10000) = (18:ℝ)/10000 by ring]
    exact final_rows hl (by linarith) (by norm_num) le_rfl (hm.trans ht)
  · have hm := margin_decreasing (by norm_num : (198:ℝ)/1000 ≤ 360/1000) hl
    have ht : 360/1000 - p (360/1000) ≤ 1/100000 := by norm_num [p]
    rw [show h-(h-1/100000) = (1:ℝ)/100000 by ring]
    exact final_rows (by linarith) hu (by norm_num) (by norm_num) (hm.trans ht)

def P (c e v : ℝ) : ℝ :=
  ((1+c*v+e*v^2)^2 - 1) * ((1+c*v+e*v^2)^2 - v)

/-- The two coefficients of degrees 4 and 5 are grouped together. -/
theorem residual {h c e v : ℝ} (hr : Conditions h c e)
    (hv : 0 ≤ v) (hv' : v ≤ 1) : P c e v ≤ 2 * p h * v := by
  obtain ⟨hc,he,hce,hl,hq,hor⟩ := hr
  have h1 : P c e 1 ≤ 2 * p h := by
    have hd : 0 ≤ (1+c+e)^2 - 1 := by nlinarith
    have hu : (1+c+e)^2 - 1 ≤ h*(2+h) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hce)
        (show 0 ≤ 2+h+c+e by linarith)]
    unfold P p
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg (hd.trans hu) hd)]
  have ht : 0 ≤ 12*c^2 - 2*c + (4-v)*e := by
    rcases hor with ha|ha
    · have hh : 0 ≤ 4-v := by linarith
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha) hc, mul_nonneg hh he]
    · linarith only [sq_nonneg (12*c-1),ha,mul_nonneg (sub_nonneg.mpr hv') he]
  let A := c^4 + (12*c^2 - 2*c + (4-v)*e)*e + (1+v)*(12*c*e^2 + 4*c^3*e)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ 2*p h - 2*c := by linarith
  have hC : 0 ≤ 2*c - 5*c^2 - 2*e := by linarith
  have hD : 0 ≤ 2*p h - P c e 1 := sub_nonneg.mpr h1
  have hE : 0 ≤ 1-v := sub_nonneg.mpr hv'
  apply sub_nonneg.mp
  rw [show 2*p h*v - P c e v =
      v^3*(2*p h - P c e 1) + (1-v)*(
        (2*p h-2*c)*v*(1+v) + (2*c-5*c^2-2*e)*v^2 +
        v^3*(A + (1+v+v^2)*(6*c^2*e^2+4*e^3) +
          (1+v+v^2+v^3)*(4*c*e^3) +
          (1+v+v^2+v^3+v^4)*e^4)) by unfold P A; ring]
  positivity

/-- The quadratic satisfied by H² and the choice of the larger root. -/
theorem root_data {ρ y z : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hz : 0 ≤ z) (hyz : z ≤ y) :
    (H ρ y z ^ 2 - y^2) * (H ρ y z ^ 2 - z^2) = (1-ρ^2)*y^2*z^2 ∧
    y^2+z^2 ≤ 2 * H ρ y z ^ 2 := by
  have hy := hz.trans hyz
  let a := Real.sqrt (y^2 + z^2 + 2*ρ*y*z)
  let b := Real.sqrt (y^2 + z^2 - 2*ρ*y*z)
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have b0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha : a^2 = y^2 + z^2 + 2*ρ*y*z := Real.sq_sqrt (by positivity)
  have hb : b^2 = y^2 + z^2 - 2*ρ*y*z := Real.sq_sqrt (by
    linarith only [sq_nonneg (y-z),
      mul_nonneg (sub_nonneg.mpr hρ') (mul_nonneg hy hz)])
  have hH : H ρ y z ^ 2 = (y^2+z^2+a*b)/2 := by
    change ((a+b)/2)^2 = _
    linarith only [ha,hb]
  rw [hH]
  constructor
  · have hm : a^2*b^2 = (y^2+z^2+2*ρ*y*z)*(y^2+z^2-2*ρ*y*z) := by rw [ha,hb]
    linarith only [hm]
  · linarith only [mul_nonneg a0 b0]

/-- The rational expression is set to zero at y = z = 0 by the field
convention for division in Lean. -/
theorem mid_quartic {ρ c e y z : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hr : Row (height ρ) c e) (hz : 0 ≤ z) (hyz : z ≤ y) :
    y + c*z^2/y + e*z^4/y^3 ≤ H ρ y z := by
  obtain ⟨hroot,hlarge⟩ := root_data hρ hρ' hz hyz
  have hpos : 0 ≤ H ρ y z := by unfold H; positivity
  rcases (hz.trans hyz).eq_or_lt with h | hy
  · rw [← h] at hpos ⊢
    simpa using hpos
  let v := z^2/y^2
  have hv : 0 ≤ v := by unfold v; positivity
  have hv' : v ≤ 1 := (div_le_one (by positivity : 0 < y^2)).mpr
    (pow_le_pow_left₀ hz hyz 2)
  have hp := residual (row_conditions hr) hv hv'
  rw [(height_eq hρ hρ').1] at hp
  let u := y + c*z^2/y + e*z^4/y^3
  have ht : (u^2 - y^2) * (u^2 - z^2) ≤ (1-ρ^2)*y^2*z^2 := by
    convert mul_le_mul_of_nonneg_left hp (pow_nonneg hy.le 4) using 1
    · unfold u P v
      field_simp [hy.ne']
      ring
    · unfold v
      field_simp [hy.ne']
      ring
  change u ≤ H ρ y z
  by_contra! hu
  have hu' : 0 < u^2 - H ρ y z ^ 2 := by
    linarith only [mul_pos (sub_pos.mpr hu) (show 0 < u + H ρ y z by linarith)]
  have hbig : 0 < u^2 + H ρ y z ^ 2 - y^2 - z^2 := by linarith only [hu',hlarge]
  linarith only [ht,hroot,mul_pos hu' hbig]

/-- The same coefficients work for every pair, including the endpoints
of the full correlation range of Theorem 4. -/
theorem exists_mid_quartic {ρ : ℝ} (hl : 1/2 ≤ ρ) (hu : ρ ≤ 183/200) :
    ∃ c e, Row (height ρ) c e ∧ ∀ y z : ℝ, 0 ≤ z → z ≤ y →
      y + c*z^2/y + e*z^4/y^3 ≤ H ρ y z := by
  obtain ⟨h₁,h₂⟩ := height_range hl hu
  obtain ⟨c,e,hr⟩ := row_exists h₁ h₂
  exact ⟨c,e,hr,fun _ _ hz hyz => mid_quartic (by linarith) (by linarith) hr hz hyz⟩

end NoiseStability.MidQuartic
