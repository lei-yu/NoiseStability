import NoiseStability.Removal
import NoiseStability.Expansion

/-!
# A boundary bound from a removal profile at vanishing noise

The estimate is valid in every dimension and at every mean. The profile
only needs to work in some fixed right neighborhood of zero noise.
-/
noncomputable section
namespace NoiseStability.Removal
open Filter Topology Pair

theorem boundary_refined {n : ℕ} {f : Cube n → ℝ} (hf : Boolean f)
    {B : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hB : ∀ {σ : ℝ}, 0 ≤ σ → σ ≤ r → Refined σ B) :
    B (1-avg f) ≤ boundary (1/2) f := by
  let e : Cube n → ℝ := fun x => 1 - f x
  have be : Boolean e := by
    intro x
    rcases hf x with h|h <;> simp [e,h]
  have me : avg e = 1-avg f := by unfold e; rw [avg_sub, avg_const]
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hq := (tendsto_const_nhds (x := (1:ℝ))).sub hp
  have hs : Tendsto sigma (𝓝[>] 0) (𝓝 0) := by simpa [sigma] using (hp.mul hq).sqrt
  have ht : Tendsto (fun p : ℝ => Real.sqrt (1-p)*B (1-avg f)) (𝓝[>] 0) (𝓝 (B (1-avg f))) := by
    simpa using hq.sqrt.mul_const (B (1-avg f))
  have hv : Tendsto (fun p : ℝ => (half (1-2*p) f-avg f)/Real.sqrt p)
      (𝓝[>] 0) (𝓝 (boundary (1/2) f)) := by
    simpa only [half, score, Real.sqrt_eq_rpow] using
      first_variation hf (α := 1/2) (by norm_num) (by norm_num)
  apply le_of_tendsto_of_tendsto ht hv
  filter_upwards [self_mem_nhdsWithin, hp.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    hs.eventually (gt_mem_nhds hr),
    hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 202/1000))] with p hp0 hp1 hsr hsm
  have h0 : 0 < p := hp0
  have h1 : p < 1 := hp1
  have hσ : 0 < sigma p := Real.sqrt_pos.mpr (mul_pos h0 (sub_pos.mpr h1))
  have hw := refined h0.le h1.le hσ (le_of_lt hsm) (hB hσ.le (le_of_lt hsr)) be
  rw [me] at hw
  simp only [e, noise_compl, sub_sub_cancel, avg_sub, avg_noise] at hw
  rw [le_div_iff₀ (Real.sqrt_pos.mpr h0)]
  calc
    _ = sigma p * B (1 - avg f) := by unfold sigma; rw [Real.sqrt_mul h0.le]; ring
    _ ≤ _ := hw

end NoiseStability.Removal
