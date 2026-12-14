import NoiseStability.EndRanges
import NoiseStability.Sharpness

/-!
# From positive noise to the outside boundary

The limit uses the explicitly differentiated noise polynomial. The quantitative
result has separate inputs for the far regime and the two horizontal bounds.
No monotonicity of distance to a dictator under sorting is presumed.
-/

noncomputable section
namespace NoiseStability
open Filter Topology Compression Removal

variable {n : ℕ} {f g : Cube n → ℝ} {α : ℝ}

theorem half_variation (hf : Boolean f) (hb : Balanced f) :
    Tendsto (fun p : ℝ => (half (1-2*p) f - 1/2) / Real.sqrt p)
      (𝓝[>] 0) (𝓝 (boundary (1/2) f)) := by
  unfold Balanced at hb
  simpa only [half, score, Real.sqrt_eq_rpow, hb] using
    first_variation hf (α := 1/2) (by norm_num) (by norm_num)

theorem boundary_order (hf : Boolean f) (hb : Balanced f) (hg : Boolean g)
    (hg' : Balanced g) (he : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → half ρ f ≤ half ρ g) :
    boundary (1/2) f ≤ boundary (1/2) g := by
  apply le_of_tendsto_of_tendsto (half_variation hf hb) (half_variation hg hg')
  have h : ∀ᶠ p : ℝ in 𝓝[>] 0, p < 1/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [h, self_mem_nhdsWithin] with p hp hp0
  have h0 : 0 < p := hp0
  exact div_le_div_of_nonneg_right (sub_le_sub (he (1-2*p)
    (by linarith) (by linarith)) le_rfl) (Real.sqrt_nonneg _)

theorem boundary_of_half (hf : Boolean f) (hb : Balanced f)
    (he : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → benchmark ρ ≤ half ρ f) :
    1/2 ≤ boundary (1/2) f := by
  let d := coordinate (0 : Fin 1) true
  have hu := half_variation (coordinate_boolean (0 : Fin 1) true) (coordinate_balanced _ _)
  rw [boundary_coordinate] at hu
  apply le_of_tendsto_of_tendsto hu (half_variation hf hb)
  have h : ∀ᶠ p : ℝ in 𝓝[>] 0, p < 1/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [h, self_mem_nhdsWithin] with p hp hp0
  have h0 : 0 < p := hp0
  have hd : half (1-2*p) d = benchmark (1-2*p) :=
    score_dictator _ _ (coordinate_dictator _ _)
  exact div_le_div_of_nonneg_right (sub_le_sub
    (hd.le.trans (he _ (by linarith) (by linarith))) le_rfl) (Real.sqrt_nonneg _)

lemma degree_gap (hf : Boolean f) (x : Cube n) : degree f x = 0 ∨ 1 ≤ degree f x := by
  by_cases h : ∀ i : Fin n, f (reflect i x) = 0
  · exact Or.inl (Finset.sum_eq_zero (fun i _ => h i))
  push_neg at h
  obtain ⟨i,hi⟩ := h
  have hv : f (reflect i x) = 1 := (hf _).resolve_left hi
  exact Or.inr (hv.ge.trans (Finset.single_le_sum
    (f := fun j => f (reflect j x)) (fun j _ => (hf.mem _).1) (Finset.mem_univ i)))

theorem boundary_mono (hf : Boolean f) (ha : 1/2 ≤ α) :
    boundary (1/2) f ≤ boundary α f := by
  apply avg_mono
  intro x
  split
  · rcases degree_gap hf x with hz | h
    · rw [hz, Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0),
        Real.zero_rpow (by linarith : α ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_le h ha
  · exact le_rfl

namespace Boundary

def dist (f : Cube n → ℝ) (i : Fin n) (b : Bool) := disagreement f (coordinate i b)

private def err (f : Cube n → ℝ) (i : Fin n) (b : Bool) (x : Cube n) : ℝ :=
  if f x = coordinate i b x then 0 else 1

lemma other (hf : Boolean f) {i j : Fin n} (h : j ≠ i) (b : Bool) :
    dist (sortBit i f) j b = dist f j b := by
  have hw (x : Cube n) : err (sortBit i f) j b x + err (sortBit i f) j b (reflect i x) =
      err f j b x + err f j b (reflect i x) := by
    simp only [err, coordinate, reflect_other h, sortBit, reflect_at, reflect_twice]
    rcases Bool.eq_false_or_eq_true (x i) with hi | hi <;> rcases hf x with h₁|h₁ <;>
      rcases hf (reflect i x) with h₂|h₂ <;> by_cases hj : x j = b <;> norm_num [hi,h₁,h₂,hj]
  have ha := avg_pair i (err (sortBit i f) j b)
  simp_rw [hw] at ha
  rw [avg_pair] at ha
  change avg (err (sortBit i f) j b) = avg (err f j b)
  linarith only [ha]

lemma either_sign (hf : Boolean f) (i : Fin n) : ∃ b, dist f i b ≤ 1/2 := by
  have hw : (fun x => err f i true x + err f i false x) = fun _ => (1:ℝ) := by
    funext x
    rcases hf x with h|h <;> cases hx : x i <;> norm_num [err, h, coordinate, hx]
  have hh := congrArg avg hw
  rw [avg_add, avg_const] at hh
  by_cases h : dist f i true ≤ 1/2
  · exact ⟨true,h⟩
  change ¬ avg (err f i true) ≤ 1/2 at h
  exact ⟨false, show avg (err f i false) ≤ 1/2 by linarith⟩

/-- At the time a coordinate is sorted, both of its old distances are
still the original ones. All later sorts preserve its new distance. -/
def Record (f g : Cube n → ℝ) (i : Fin n) : Prop :=
  ∃ v : Cube n → ℝ, Boolean v ∧ Balanced v ∧ boundary (1/2) v ≤ boundary (1/2) f ∧
    (∀ b, dist v i b = dist f i b) ∧ dist (sortBit i v) i true = dist g i true

theorem sorting (hf : Boolean f) (hb : Balanced f) (s : Finset (Fin n)) :
    ∃ g : Cube n → ℝ, Boolean g ∧ Balanced g ∧ Up s g ∧
      boundary (1/2) g ≤ boundary (1/2) f ∧ (∀ i ∈ s, Record f g i) ∧
      (∀ i ∉ s, ∀ b, dist g i b = dist f i b) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨f,hf,hb,?_,le_rfl,by simp,fun _ _ _ => rfl⟩
    intro x y _ h
    rw [show x = y from funext (fun j => h j (by simp))]
  | insert i s hi ih =>
    obtain ⟨g, bg, dg, ug, hg, hr, hn⟩ := ih
    have ds : Balanced (sortBit i g) := (avg_sort i g).trans dg
    have bs := sort_boolean i bg
    refine ⟨sortBit i g, bs, ds, up_sort ug i, ?_, ?_, ?_⟩
    · exact (boundary_order bs ds bg dg (fun _ a b => (compress_bit a b bg i).1)).trans hg
    · intro j hj
      by_cases he : j = i
      · subst j
        exact ⟨g,bg,dg,hg,hn i hi,rfl⟩
      obtain ⟨v,bv,dv,hv,ev,es⟩ := hr j ((Finset.mem_insert.mp hj).resolve_left he)
      exact ⟨v,bv,dv,hv,ev,es.trans (other bg he true).symm⟩
    · intro j hj b
      rw [Finset.mem_insert, not_or] at hj
      exact (other bg hj.1 b).trans (hn j hj.2 b)

def FarEstimate : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 → Real.sqrt (1-ρ^2) ≤ 1/400 → HighInputs ρ

theorem far_limit (C : FarEstimate) (hf : Boolean f) (hb : Balanced f)
    (hm : Monotone f) (hd : Far f (1/125)) : 50012/100000 ≤ boundary (1/2) f := by
  let s := fun p : ℝ => 2 * Real.sqrt p * Real.sqrt (1-p)
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hq := (tendsto_const_nhds (x := (1:ℝ)) |>.sub hp).sqrt
  have hs : Tendsto s (𝓝[>] 0) (𝓝 0) := by
    simpa [s] using ((tendsto_const_nhds (x := (2:ℝ))).mul hp.sqrt).mul hq
  have H : Tendsto (fun p : ℝ => 50012/100000 * Real.sqrt (1-p) / (1+12/100*s p))
      (𝓝[>] 0) (𝓝 (50012/100000)) := by
    have hd' := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (12/100:ℝ))).mul hs)
    simpa using (((tendsto_const_nhds (x := (50012/100000:ℝ))).mul hq).div hd' (by norm_num))
  apply le_of_tendsto_of_tendsto H (half_variation hf hb)
  filter_upwards [self_mem_nhdsWithin, hp.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/400))] with p h0 h1 h2
  have hp0 : 0 < p := h0
  have hp1 : p < 1/2 := h1
  have hs0 : s p < 1/400 := h2
  have he : Real.sqrt (1-(1-2*p)^2) = s p := by
    have he' : 1-(1-2*p)^2 = (s p)^2 := by
      unfold s
      rw [mul_pow, mul_pow, Real.sq_sqrt hp0.le, Real.sq_sqrt (by linarith)]
      ring
    rw [he', Real.sqrt_sq (by unfold s; positivity)]
  have h := C (1-2*p) (by linarith) (by linarith) (he.le.trans hs0.le) hf hm hb hd
  rw [he, highBound] at h
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hp0)]
  have hc : 50012/100000 * Real.sqrt (1-p) / (1+12/100*s p) * Real.sqrt p =
      25006/100000*s p / (1+12/100*s p) := by unfold s; ring
  rw [hc]
  linarith only [h]

/-! ## The contribution within a section

Here the normalization remains that of the full cube. Thus the right
sides in Horizontal are one half of the corresponding slice bounds.
-/

def hor (f : Cube n → ℝ) (i : Fin n) (x : Cube n) := degree f x - f (reflect i x)

def localCost (f : Cube n → ℝ) (i : Fin n) (b : Bool) (j : ℝ) (x : Cube n) : ℝ :=
  if x i = b ∧ f x = 0 then Real.sqrt (j + hor f i x) - Real.sqrt j else 0

def D (t : ℝ) := (18/10)*t*(1-t)/(1+7*t)

structure Horizontal : Prop where
  small : ∀ {k : ℕ} {v : Cube k → ℝ}, Boolean v → Balanced v →
    ∀ (i : Fin k) (b : Bool), dist v i b ≤ 1/100 →
      dist v i b + min (28/100 * dist v i b) (12/100000) ≤ avg (localCost v i b 0)
  shifted : ∀ {k : ℕ} {v : Cube k → ℝ}, Boolean v → Balanced v →
    ∀ (i : Fin k) (b : Bool), 1/100 ≤ dist v i b → dist v i b ≤ 1/2 →
      D (dist v i b)/2 ≤ avg (localCost v i (!b) 1)

lemma hor_nonneg (hf : Boolean f) (i : Fin n) (x : Cube n) : 0 ≤ hor f i x :=
  sub_nonneg.mpr (Finset.single_le_sum (f := fun j => f (reflect j x))
    (fun _ _ => (hf.mem _).1) (Finset.mem_univ i))

def price (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  if f x = 0 then Real.sqrt (degree f x) else 0

private lemma paired (v w : Cube n → ℝ) (i : Fin n)
    (h : ∀ x, 1 ≤ v x + w x + (v (reflect i x) + w (reflect i x))) :
    1/2 ≤ avg v + avg w := by
  have h' := avg_mono (f := fun _ => (1:ℝ))
    (g := fun x => v x + w x + (v (reflect i x) + w (reflect i x))) h
  rw [avg_const, avg_pair i (fun x => v x + w x), avg_add] at h'
  linarith only [h']

lemma bound_small (hf : Boolean f) (i : Fin n) (b : Bool) :
    1/2 - dist f i b + avg (localCost f i b 0) ≤ boundary (1/2) f := by
  let v : Cube n → ℝ := fun x => if x i ≠ b ∧ f x = 0 then f (reflect i x) else 0
  have h₁ : 1/2 ≤ avg v + dist f i b := by
    apply paired v (err f i b) i
    intro x
    simp only [v, err, coordinate, reflect_at, reflect_twice]
    cases b <;> rcases Bool.eq_false_or_eq_true (x i) with hi | hi <;> rcases hf x with hx | hx <;>
      rcases hf (reflect i x) with hy | hy <;> norm_num [hi,hx,hy]
  have h₂ : avg (fun x => v x + localCost f i b 0 x) ≤ avg (price f) := by
    apply avg_mono
    intro x
    have hh := hor_nonneg hf i x
    by_cases hx : f x = 0
    · by_cases hi : x i = b
      · simp [v, localCost, price, hi, hx, hor, sub_le_self _ (hf.mem (reflect i x)).1,
          Real.sqrt_le_sqrt (sub_le_self (degree f x) (hf.mem (reflect i x)).1)]
      · have he : f (reflect i x) ≤ Real.sqrt (degree f x) := by
          rcases hf (reflect i x) with h|h
          · rw [h]
            apply Real.sqrt_nonneg
          · rw [h]
            exact Real.one_le_sqrt.mpr (by unfold hor at hh; linarith)
        simpa [v, localCost, price, hi, hx] using he
    · simp [v, price, localCost, hx]
  rw [avg_add] at h₂
  have he : boundary (1/2) f = avg (price f) := by
    unfold boundary price
    simp only [Real.sqrt_eq_rpow]
  rw [he]
  linarith only [h₁,h₂]

lemma bound_large (hf : Boolean f) (i : Fin n) (b : Bool) :
    1/2 - dist (sortBit i f) i true + avg (localCost f i b 1) ≤ boundary (1/2) f := by
  let v : Cube n → ℝ := fun x => if f x = 0 then f (reflect i x) else 0
  have h₁ : 1/2 ≤ avg v + dist (sortBit i f) i true := by
    apply paired v (err (sortBit i f) i true) i
    intro x
    simp only [v, err, coordinate, sortBit, reflect_at, reflect_twice]
    rcases Bool.eq_false_or_eq_true (x i) with hi | hi <;> rcases hf x with hx | hx <;>
      rcases hf (reflect i x) with hy | hy <;> norm_num [hi,hx,hy]
  have h₂ : avg (fun x => v x + localCost f i b 1 x) ≤ avg (price f) := by
    apply avg_mono
    intro x
    have hh := hor_nonneg hf i x
    unfold hor at hh
    by_cases hx : f x = 0
    · by_cases hi : x i = b
      · rcases hf (reflect i x) with h|h
        · have hn : 0 ≤ degree f x := by linarith
          have hle : Real.sqrt (1+degree f x) ≤ 1 + Real.sqrt (degree f x) := by
            apply le_of_sq_le_sq _ (by positivity)
            rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt hn]
            linarith [Real.sqrt_nonneg (degree f x)]
          simp [v, localCost, price, hi, hx, hor, h]
          linarith
        · simp [v, localCost, price, hi, hx, hor, h,
            show 1+(degree f x-1) = degree f x by ring]
      · have he : f (reflect i x) ≤ Real.sqrt (degree f x) := by
          rcases hf (reflect i x) with h|h
          · rw [h]
            apply Real.sqrt_nonneg
          · rw [h]
            exact Real.one_le_sqrt.mpr (by linarith)
        simpa [v, localCost, price, hi, hx] using he
    · simp [v, price, localCost, hx]
  rw [avg_add] at h₂
  have he : boundary (1/2) f = avg (price f) := by
    unfold boundary price
    simp only [Real.sqrt_eq_rpow]
  rw [he]
  linarith only [h₁,h₂]

lemma D_bound {t : ℝ} (h : 1/100 ≤ t) (h' : t ≤ 1/2) : 1624/100000 ≤ D t := by
  unfold D
  rw [le_div_iff₀ (by linarith)]
  linarith only [h,h',mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]

/-- The existential form equals the bound with the minimum distance.
In the reverse direction one can choose a nearest signed coordinate. -/
def Quantitative (α : ℝ) (f : Cube n → ℝ) : Prop :=
  ∃ (i : Fin n) (b : Bool), 1/2 + min (28/100 * dist f i b) (12/100000) ≤ boundary α f

theorem quantitative (C : FarEstimate) (L : Horizontal) (hn : 0 < n)
    (hf : Boolean f) (hb : Balanced f) (ha : 1/2 ≤ α) : Quantitative α f := by
  obtain ⟨g,bg,dg,mg,hg,hr,_⟩ := sorting hf hb Finset.univ
  have hα := boundary_mono hf ha
  by_cases h : Far g (1/125)
  · have hm : Monotone g := fun x y hxy => mg x y hxy (by simp)
    have hl := far_limit C bg dg hm h
    refine ⟨⟨0,hn⟩, true, ?_⟩
    exact (add_le_add le_rfl (min_le_right _ _)).trans (by linarith)
  unfold Far at h
  push_neg at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨v,bv,dv,hv,ev,es⟩ := hr i (Finset.mem_univ _)
  obtain ⟨b,ht⟩ := either_sign bv i
  refine ⟨i,b,?_⟩
  rw [← ev b]
  rcases le_total (dist v i b) (1/100) with hu | hu
  · have ha' := bound_small bv i b
    have he := L.small bv dv i b hu
    linarith only [ha',he,hv,hα]
  · have ha' := bound_large bv i (!b)
    have he := L.shifted bv dv i b hu ht
    have hd := D_bound hu ht
    have hdist : dist (sortBit i v) i true < 1/125 := es.trans_lt hi
    exact (add_le_add le_rfl (min_le_right _ _)).trans (by linarith)

theorem rigidity (h : Quantitative α f) :
    boundary α f = 1/2 ↔ Dictator f := by
  constructor
  · intro he
    by_contra hn
    obtain ⟨i,b,hi⟩ := h
    have hd : 0 < dist f i b := dist_pos hn i b
    have hm : 0 < min (28/100 * dist f i b) (12/100000) :=
      lt_min (by positivity) (by norm_num)
    linarith only [he,hi,hm]
  · rintro ⟨i,b,he⟩
    rw [show f = coordinate i b from funext he, boundary_coordinate]

end Boundary
end NoiseStability
