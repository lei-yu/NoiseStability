import NoiseStability.Transfer

/-!
# A sufficient range condition, with the two-bit case as an application

This is a direct proof of a special case of the main result. It does not
invoke any of the numerical profile estimates. The chord estimate is kept
quantitative so the second-moment theorem also gives rigidity.
-/
noncomputable section
namespace NoiseStability
variable {n : ℕ} {ρ : ℝ} {f : Cube n → ℝ}

lemma chord_deficit {p q t : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1)
    (hs : p+q = 1) (ht : p ≤ t) (ht' : t ≤ q) :
    t - p*q - t^2 ≤ 4 * ((Real.sqrt p + Real.sqrt q) * Real.sqrt t - t - Real.sqrt p * Real.sqrt q) := by
  have hn := hp.trans ht
  have hqn := hn.trans ht'
  have hz := Real.sqrt_nonneg t
  have ha := Real.sqrt_le_sqrt ht
  have hb := Real.sqrt_le_sqrt ht'
  have h1 : Real.sqrt q ≤ 1 := by simpa using Real.sqrt_le_sqrt hq
  have h2 : 0 ≤ (Real.sqrt t - Real.sqrt p) * (Real.sqrt q - Real.sqrt t) :=
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  have h3 : (Real.sqrt t + Real.sqrt p)*(Real.sqrt q + Real.sqrt t) ≤ 4 := by
    have k := mul_le_mul (show Real.sqrt t + Real.sqrt p ≤ 2 by linarith)
      (show Real.sqrt q + Real.sqrt t ≤ 2 by linarith)
      (show 0 ≤ Real.sqrt q + Real.sqrt t by positivity) (show (0:ℝ) ≤ 2 by norm_num)
    linarith
  calc
    _ = (t-p)*(q-t) := by linarith only [congrArg (fun v : ℝ => v*t) hs]
    _ = (Real.sqrt t - Real.sqrt p) * (Real.sqrt q - Real.sqrt t) *
        ((Real.sqrt t + Real.sqrt p)*(Real.sqrt q + Real.sqrt t)) := by
          calc
            _ = (Real.sqrt t ^ 2 - Real.sqrt p ^ 2)*(Real.sqrt q ^ 2 - Real.sqrt t ^ 2) := by
              rw [Real.sq_sqrt hn, Real.sq_sqrt hp, Real.sq_sqrt hqn]
            _ = _ := by ring
    _ ≤ (Real.sqrt t - Real.sqrt p) * (Real.sqrt q - Real.sqrt t) * 4 :=
      mul_le_mul_of_nonneg_left h3 h2
    _ = _ := by linarith only [Real.sq_sqrt hn]

def InBand (ρ : ℝ) (f : Cube n → ℝ) : Prop :=
  ∀ x, (1 - ρ)/2 ≤ noise ρ f x ∧ noise ρ f x ≤ (1 + ρ)/2

theorem band_gap (hρ' : ρ < 1) (hb : Balanced f) (hr : InBand ρ f) :
    (((1-ρ)/2)^2+((1+ρ)/2)^2)/2 - avg (fun x => (noise ρ f x)^2) ≤
    4 * (Real.sqrt ((1-ρ)/2) + Real.sqrt ((1+ρ)/2)) * (half ρ f - benchmark ρ) := by
  let p := (1-ρ)/2
  let q := (1+ρ)/2
  have hp : 0 ≤ p := by unfold p; linarith
  have hq : q ≤ 1 := by unfold q; linarith
  have hs : p + q = 1 := by unfold p q; ring
  have hqn : 0 ≤ q := by
    have hh := (hr (fun _ => false)).1.trans (hr (fun _ => false)).2
    exact hp.trans hh
  have h : avg (fun x => noise ρ f x - p*q - (noise ρ f x)^2) ≤
      avg (fun x => 4 * ((Real.sqrt p + Real.sqrt q) * Real.sqrt (noise ρ f x)
        - noise ρ f x - Real.sqrt p * Real.sqrt q)) :=
    avg_mono (fun x => chord_deficit hp hq hs (hr x).1 (hr x).2)
  unfold Balanced at hb
  rw [avg_sub, avg_sub, avg_const, avg_mul, avg_sub, avg_sub, avg_mul,
      avg_const, avg_noise, hb] at h
  change (p^2+q^2)/2 - _ ≤
    4 * (Real.sqrt p + Real.sqrt q) * (avg (fun x => Real.sqrt (noise ρ f x)) -
      (Real.sqrt p + Real.sqrt q)/2)
  linarith only [h, Real.sq_sqrt hp, Real.sq_sqrt hqn, hs,
    congrArg (fun z : ℝ => z ^ 2) hs]

theorem sharp_of_band (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hf : Boolean f) (hb : Balanced f) (hr : InBand ρ f) : SharpHalf ρ f := by
  by_cases hd : Dictator f
  · have he : half ρ f = benchmark ρ := score_dictator Real.sqrt ρ hd
    exact ⟨he.ge, fun _ => hd, fun _ => he⟩
  have h := lt_of_lt_of_le (sub_pos.mpr (second_moment_strict hρ hρ' hf hb hd))
    (band_gap hρ' hb hr)
  have h' : benchmark ρ < half ρ f :=
    sub_pos.mp (pos_of_mul_pos_right h (by positivity))
  exact ⟨h'.le, fun he => (h'.ne he.symm).elim, fun hd' => (hd hd').elim⟩

namespace Small
open Second

def star : Cube 0 := fun _ => false

theorem sum_zero (g : Cube 0 → ℝ) : ∑ x, g x = g star := by
  rw [Finset.sum_eq_single_of_mem star (Finset.mem_univ _)]
  intro x _ h
  exact (h (Subsingleton.elim x star)).elim

theorem avg_zero (g : Cube 0 → ℝ) : avg g = g star := by
  have h : g = fun _ => g star := funext fun i => congrArg g (Subsingleton.elim i star)
  exact (congrArg avg h).trans (avg_const _ _)

def node (a b : Bool) : Cube 2 := prepend a (prepend b star)

theorem avg_two (g : Cube 2 → ℝ) : avg g =
    (g (node false false) + g (node false true) +
     g (node true false) + g (node true true)) / 4 := by
  rw [avg_split, avg_split, avg_split, avg_zero, avg_zero, avg_zero, avg_zero]
  unfold node
  ring

theorem exhaust_two (x : Cube 2) : ∃ a b : Bool, x = node a b := by
  obtain ⟨⟨a, w⟩, he⟩ := (glue 1).surjective x
  obtain ⟨⟨b, z⟩, he'⟩ := (glue 0).surjective w
  have hz : z = star := Subsingleton.elim _ _
  subst z
  subst w
  exact ⟨a,b,he.symm⟩

/-- On a two-cube, all outputs other than the input and its antipode have
the same transition probability. Balance supplies their total mass. -/
theorem two_formula {g : Cube 2 → ℝ} (hb : Balanced g) (ρ : ℝ) (a b : Bool) :
    noise ρ g (node a b) = (1-ρ^2)/2 + ρ*((1+ρ)/2)*g (node a b) -
      ρ*((1-ρ)/2)*g (node (!a) (!b)) := by
  unfold Balanced at hb
  rw [avg_two] at hb
  have ht : g (node false false) + g (node false true) +
      g (node true false) + g (node true true) = 2 := by linarith
  have he := congrArg (fun t : ℝ => t * ((1-ρ^2)/4)) ht
  have hw : weight ρ star star = 1 := by simp [weight]
  unfold noise
  rw [sum_split, sum_split, sum_split, sum_zero, sum_zero, sum_zero, sum_zero]
  unfold node at *
  cases a <;> cases b <;>
    simp [weight_prepend, hw, bitWeight] <;> linarith only [he]

theorem two_band (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    {g : Cube 2 → ℝ} (hf : Boolean g) (hb : Balanced g) : InBand ρ g := by
  intro x
  obtain ⟨a,b,rfl⟩ := exhaust_two x
  rw [two_formula hb]
  have hc : 0 ≤ ρ*((1+ρ)/2) := by positivity
  have hd : 0 ≤ ρ*((1-ρ)/2) := mul_nonneg hρ (by linarith)
  have hu := hf.mem (node a b)
  have hv := hf.mem (node (!a) (!b))
  constructor
  · linarith only [mul_nonneg hc hu.1, mul_le_of_le_one_right hd hv.2]
  · linarith only [mul_le_of_le_one_right hc hu.2, mul_nonneg hd hv.1]

theorem one_dictator {g : Cube 1 → ℝ} (hf : Boolean g) (hb : Balanced g) :
    Dictator g := by
  unfold Balanced at hb
  rw [avg_split, avg_zero, avg_zero] at hb
  refine ⟨0, if g (prepend true star) = 1 then true else false, ?_⟩
  intro x
  obtain ⟨⟨a,z⟩,rfl⟩ := (glue 0).surjective x
  have hz : z = star := Subsingleton.elim _ _
  subst z
  change g (prepend a star) = if prepend a star 0 = _ then _ else _
  rw [prepend_zero]
  rcases hf (prepend true star) with h | h
  · have h' : g (prepend false star) = 1 := by linarith
    cases a <;> simp [h, h']
  · have h' : g (prepend false star) = 0 := by linarith
    cases a <;> simp [h, h']

end Small

theorem sharp_small (hn : n ≤ 2) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hf : Boolean f) (hb : Balanced f) : SharpHalf ρ f := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases h with rfl | rfl | rfl
  · unfold Balanced at hb
    rw [Small.avg_zero] at hb
    rcases hf Small.star with H | H <;> linarith
  · have hd := Small.one_dictator hf hb
    have he : half ρ f = benchmark ρ := score_dictator _ _ hd
    exact ⟨he.ge, fun _ => hd, fun _ => he⟩
  · exact sharp_of_band hρ hρ' hf hb (Small.two_band hρ.le hρ'.le hf hb)

theorem tsallis_small (hn : n ≤ 2) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hf : Boolean f) (hb : Balanced f) {α : ℝ} (ha : 1/2 ≤ α) (ha' : α ≤ 2) :
    TsallisConclusion α ρ f :=
  tsallis_of_half hρ hρ' hf hb (fun h h' => sharp_small hn h h' hf hb) ha ha'

end NoiseStability
