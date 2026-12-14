import NoiseStability.Dictators

/-!
# Sections 4 and 5. Induction at unbalanced means

These are the induction principles, with the finite comparisons exposed
as fields. In particular the cubic estimate on the upper interval uses
the other profile in the *smaller* dimension. A comparison about all
splits is not inferred here from a finite sample.
-/
noncomputable section
namespace NoiseStability.Profiles

variable {n : ℕ} {ρ : ℝ}

def profile (ρ : ℝ) (l : ℕ) (c : ℝ) (a b : Fin l → ℝ) (m : ℝ) :=
  benchmark ρ + (m-1/2) * (c + ∑ i, a i / (m + b i))

lemma center (ρ : ℝ) (l : ℕ) (c : ℝ) (a b : Fin l → ℝ) :
    profile ρ l c a b (1/2) = benchmark ρ := by simp [profile]

def coeff (ρ m : ℝ) : ℝ := 63/100 * Real.sqrt (1-ρ^2) * (m-1/2)
def cubic (ρ : ℝ) (f : Cube n → ℝ) : ℝ :=
  avg (fun x => Real.sqrt (noise ρ f x) -
    coeff ρ (avg f) * (Real.sqrt (noise ρ f x))^3)

def upper (ρ u m : ℝ) : ℝ :=
  (1 - coeff ρ m) * m + Real.sqrt (1-ρ^2) * (1-m) * (u - 795/1000 * (1-m))

lemma cubic_center (ρ : ℝ) {f : Cube n → ℝ} (hb : Balanced f) : cubic ρ f = half ρ f := by
  unfold Balanced at hb
  simp [cubic, hb, coeff, half, score]

/-- The extra strictness is only needed at balance. -/
def Dominates (pay B m : ℝ) (f : Cube n → ℝ) : Prop :=
  B ≤ pay ∧ (m = 1/2 → pay = B → Dictator f)

/-- A permitted binary split may depend on f. A permutation of the
coordinates is allowed before forming its two children. -/
def Children (f : Cube (n+1) → ℝ) (g h : Cube n → ℝ) : Prop :=
  Boolean g ∧ Boolean h ∧ Monotone g ∧ Monotone h ∧
  avg f = (avg g + avg h)/2 ∧ avg h ≤ avg g

def Shorten (pay : {k : ℕ} → (Cube k → ℝ) → ℝ) (f : Cube (n+1) → ℝ) : Prop :=
  ∃ g : Cube n → ℝ, Boolean g ∧ Monotone g ∧ avg f = avg g ∧
    pay g = pay f ∧ (Dictator g → Dictator f)

private lemma shorter {pay : {k : ℕ} → (Cube k → ℝ) → ℝ} {f : Cube (n+1) → ℝ}
    {B : ℝ → ℝ} (h : Shorten (@pay) f)
    (ih : ∀ {g : Cube n → ℝ}, Boolean g → Monotone g →
      Dominates (pay g) (B (avg g)) (avg g) g) : Dominates (pay f) (B (avg f)) (avg f) f := by
  obtain ⟨g,hg,mg,he,hp,hd⟩ := h
  have hh := ih hg mg
  rw [he, ← hp]
  exact ⟨hh.1, fun hb eq => hd (hh.2 hb eq)⟩

/-! ## The moment comparison of Section 4 -/

structure Middle (ρ : ℝ) where
  B : ℝ → ℝ
  centered : B (1/2) = benchmark ρ
  direct : ∀ {k : ℕ} (f : Cube k → ℝ), Boolean f → Monotone f → k ≤ 5 →
    Dominates (half ρ f) (B (avg f)) (avg f) f
  tails : ∀ {k : ℕ} (f : Cube k → ℝ), Boolean f → Monotone f →
    (avg f < 6/1000 ∨ 989/1000 < avg f) → B (avg f) ≤ half ρ f
  reduce : ∀ {k : ℕ} (f : Cube (k+1) → ℝ), Boolean f → Monotone f → 5 < k+1 →
    6/1000 ≤ avg f → avg f ≤ 989/1000 →
    Shorten (fun {_} v => half ρ v) f ∨
    ∃ g h : Cube k → ℝ, Children f g h ∧
      (B (avg g) ≤ half ρ g → B (avg h) ≤ half ρ h → B (avg f) < half ρ f)

theorem mid_induction (C : Middle ρ) {f : Cube n → ℝ} (hf : Boolean f) (hm : Monotone f) :
    Dominates (half ρ f) (C.B (avg f)) (avg f) f := by
  induction n with
  | zero => exact C.direct f hf hm (by decide)
  | succ n ih =>
    by_cases hn : n+1 ≤ 5
    · exact C.direct f hf hm hn
    by_cases ht : avg f < 6/1000 ∨ 989/1000 < avg f
    · exact ⟨C.tails f hf hm ht, fun he => by rcases ht with h|h <;> linarith⟩
    push_neg at ht
    rcases C.reduce f hf hm (by omega) ht.1 ht.2 with h | ⟨g,h,⟨bg,bh,mg,mh,_,_⟩,hs⟩
    · exact shorter (B := C.B) h ih
    have hlt := hs (ih bg mg).1 (ih bh mh).1
    exact ⟨hlt.le, fun _ he => (hlt.ne he.symm).elim⟩

theorem mid (C : Middle ρ) {f : Cube n → ℝ} (hf : Boolean f) (hm : Monotone f)
    (hb : Balanced f) : SharpHalf ρ f := by
  have h := mid_induction C hf hm
  unfold Balanced at hb
  rw [hb, C.centered] at h
  exact ⟨h.1, h.2 rfl, fun hd => score_dictator _ _ hd⟩

/-! ## Simultaneous estimates in Section 5 -/

structure Cubic (ρ : ℝ) where
  B : ℝ → ℝ
  u : ℝ
  centered : B (1/2) = benchmark ρ
  cross₁ : ∀ m, 74/100 ≤ m → m ≤ 87/100 → upper ρ u m ≤ B m
  cross₂ : ∀ m, 57/64 ≤ m → m ≤ 1 → B m ≤ upper ρ u m
  small : ∀ {k : ℕ} (f : Cube k → ℝ), Boolean f → Monotone f → avg f ≤ 13/1000 →
    B (avg f) ≤ cubic ρ f
  at_one : ∀ {k : ℕ} (f : Cube k → ℝ), Boolean f → avg f = 1 →
    upper ρ u 1 ≤ cubic ρ f
  base : ∀ {k : ℕ} (f : Cube k → ℝ), Boolean f → Monotone f → k ≤ 5 →
    13/1000 ≤ avg f → avg f ≤ 57/64 → Dominates (cubic ρ f) (B (avg f)) (avg f) f
  splitP : ∀ {k : ℕ} (f : Cube (k+1) → ℝ), Boolean f → Monotone f →
    87/100 ≤ avg f → avg f < 1 →
    ∃ g h : Cube k → ℝ, Children f g h ∧
      (upper ρ u (avg g) ≤ cubic ρ g → upper ρ u (avg h) ≤ cubic ρ h →
        upper ρ u (avg f) ≤ cubic ρ f)
  splitB : ∀ {k : ℕ} (f : Cube (k+1) → ℝ), Boolean f → Monotone f →
    5 < k+1 → 13/1000 ≤ avg f → avg f ≤ 57/64 →
    Shorten (fun {_} v => cubic ρ v) f ∨
    ∃ g h : Cube k → ℝ, Children f g h ∧
      (B (avg g) ≤ cubic ρ g → B (avg h) ≤ cubic ρ h → B (avg f) < cubic ρ f)

private lemma mean_le {f : Cube n → ℝ} (hf : Boolean f) : avg f ≤ 1 :=
  (avg_mono (g := fun _ => 1) (fun x => (hf.mem x).2)).trans_eq (avg_const n 1)

theorem simultaneous (C : Cubic ρ) {f : Cube n → ℝ} (hf : Boolean f) (hm : Monotone f) :
    Dominates (cubic ρ f) (C.B (avg f)) (avg f) f ∧
    (87/100 ≤ avg f → upper ρ C.u (avg f) ≤ cubic ρ f) := by
  induction n with
  | zero =>
    have hconst : avg f = f (fun _ => false) := by
      have e : f = fun _ => f (fun _ => false) :=
        funext fun i => congrArg f (Subsingleton.elim i _)
      exact (congrArg avg e).trans (avg_const _ _)
    rcases hf (fun _ => false) with h | h
    · have hz := hconst.trans h
      exact ⟨⟨C.small f hf hm (by linarith), fun he => by linarith⟩, fun hh => by linarith⟩
    · have ho := hconst.trans h
      have hu := C.at_one f hf ho
      rw [ho]
      exact ⟨⟨(C.cross₂ _ (by norm_num) le_rfl).trans hu, fun h => by norm_num at h⟩,
        fun _ => hu⟩
  | succ n ih =>
    have hP : 87/100 ≤ avg f → upper ρ C.u (avg f) ≤ cubic ρ f := by
      intro h
      rcases (mean_le hf).eq_or_lt with he | hlt
      · rw [he]
        exact C.at_one f hf he
      obtain ⟨g,k,⟨bg,bk,mg,mk,havg,_⟩,test⟩ := C.splitP f hf hm h hlt
      have sub (v : Cube n → ℝ) (bv : Boolean v) (mv : Monotone v) (hv : 74/100 ≤ avg v) :
          upper ρ C.u (avg v) ≤ cubic ρ v := by
        rcases le_total (87/100) (avg v) with hl | hr
        · exact (ih bv mv).2 hl
        · exact (C.cross₁ _ hv hr).trans (ih bv mv).1.1
      exact test (sub g bg mg (by linarith [mean_le bk])) (sub k bk mk (by linarith [mean_le bg]))
    refine ⟨?_, hP⟩
    rcases le_total (avg f) (13/1000) with h | h
    · exact ⟨C.small f hf hm h, fun he => by linarith⟩
    rcases le_total (57/64) (avg f) with hu | hu
    · exact ⟨(C.cross₂ _ hu (mean_le hf)).trans (hP (by linarith)), fun he => by linarith⟩
    by_cases hn : n+1 ≤ 5
    · exact C.base f hf hm hn h hu
    rcases C.splitB f hf hm (by omega) h hu with h0 | ⟨g,k,⟨bg,bk,mg,mk,_,_⟩,test⟩
    · exact shorter (B := C.B) h0 (fun bg mg => (ih bg mg).1)
    have ht := test (ih bg mg).1.1 (ih bk mk).1.1
    exact ⟨ht.le, fun _ he => (ht.ne he.symm).elim⟩

theorem cubic_sharp (C : Cubic ρ) {f : Cube n → ℝ}
    (hf : Boolean f) (hm : Monotone f) (hb : Balanced f) : SharpHalf ρ f := by
  have h := (simultaneous C hf hm).1
  have he := cubic_center ρ hb
  unfold Balanced at hb
  rw [hb, C.centered, he] at h
  exact ⟨h.1, h.2 rfl, fun hd => score_dictator _ _ hd⟩

end NoiseStability.Profiles
