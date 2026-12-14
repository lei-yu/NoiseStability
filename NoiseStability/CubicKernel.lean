import NoiseStability.CubicRows

/-!
# Lower bound on the normalized two-point increment in Section 5
The cubic cost uses v = H₀ / y - 1 and j = 2v + v².
-/
noncomputable section
namespace NoiseStability.CubicCheck

def c (h : ℝ) := (h*(2+h))^2/2
def den (h t : ℝ) := 1-t*(1-13/5*c h)+t^2*(h*(2+h)^2/2-13/5*c h)
def num (h t : ℝ) := 2*c h*t*den h t+(c h)^2*t^2
def residue (h t : ℝ) := 2*c h*t*den h t^4-num h t*((1-t)*den h t^2+num h t)

theorem den_eq {h : ℝ} (hh : 0 < h) (t : ℝ) :
    den h t = (1-t)*(1+13/5*c h*t)+c h/h*t^2 := by
  unfold den c
  field_simp
  ring

theorem den_pos {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 < den h t := by
  rw [den_eq hh]
  have hc : 0 < c h := by unfold c; positivity
  rcases ht'.eq_or_lt with he|he
  · rw [he]
    simp only [sub_self, zero_mul, zero_add]
    positivity
  · have := sub_pos.mpr he
    positivity

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem identity (w t : ℝ) :
    residue ((30+7*w)/200) t = c ((30+7*w)/200) * t^2 * (1-t) * cert w t := by
  unfold residue num den c cert row0 row1 row2 row3 row4 row5 row6
  ring

theorem mark05 {h t : ℝ} (hh : 3/20 ≤ h) (hh' : h ≤ 37/200)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 2*c h*t*den h t^4-num h t*((1-t)*den h t^2+num h t) := by
  let w := (200*h-30)/7
  have he : (30+7*w)/200 = h := by unfold w; ring
  have hi := identity w t
  rw [he] at hi
  have hc := cert_nn (w := w) (by unfold w; linarith) (by unfold w; linarith) ht ht'
  change 0 ≤ residue h t
  rw [hi]
  have := sub_nonneg.mpr ht'
  unfold c
  positivity

theorem increment {h t v : ℝ} (hh : 3/20 ≤ h) (hh' : h ≤ 37/200)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v)
    (hj : (2*v+v^2)*(1-t+(2*v+v^2)) = 2*c h*t) :
    c h*t/den h t ≤ v := by
  have hd := den_pos (show 0 < h by linarith) ht ht'
  let d := den h t
  let u := num h t
  let z := c h*t/d
  have hd' : 0 < d := hd
  have hz : 0 ≤ z := by unfold z c; positivity
  have hfix : 2*z+z^2 = u / d^2 := by
    change 2*(c h*t/d)+(c h*t/d)^2 = (2*c h*t*d+(c h)^2*t^2)/d^2
    field_simp
    ring
  have hpoly : u*((1-t)*d^2+u) ≤ 2*c h*t*d^4 := sub_nonneg.mp (mark05 hh hh' ht ht')
  have hle : (2*z+z^2)*(1-t+(2*z+z^2)) ≤ (2*v+v^2)*(1-t+(2*v+v^2)) := by
    rw [hfix, hj]
    calc
      _ = u*((1-t)*d^2+u)/d^4 := by field_simp; ring_nf; simp
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr hpoly
  change z ≤ v
  apply le_of_not_gt
  intro hn
  have hlt : 2*v+v^2 < 2*z+z^2 := by linarith only [hn, pow_le_pow_left₀ hv hn.le 2]
  have hpos := mul_pos (sub_pos.mpr hlt)
    (show 0 < 1-t+(2*z+z^2)+(2*v+v^2) by nlinarith)
  linarith only [hpos,hle]

end NoiseStability.CubicCheck
