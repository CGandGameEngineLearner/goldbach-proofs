import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Weigh

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Goldbach Proofs TothGreenKernelDurationMixture.duration
   at 3ce03507647e for bounded observables varying with the displacement. -/
noncomputable section
namespace DistantBridge
open TothGreen MeasureTheory Filter Topology
open scoped Real
variable {d : ℕ}

lemma moving_duration (hd : 3 ≤ d) (b : ℕ → ℝ) (z : ℕ → Fin d → ℤ)
    (hb : Tendsto b atTop atTop)
    (hz : Tendsto (fun n => radius (z n) / Real.sqrt (b n)) atTop atTop)
    (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (hm : ∀ n t, |f n t| ≤ 1)
    (hf : Tendsto (fun n => radius (z n)^2) atTop atTop →
      ∀ {x : ℝ} {y : ℕ → ℝ}, 0 < x → Tendsto y atTop (𝓝 x) →
        Tendsto (fun n => f n (y n)) atTop (𝓝 (g x))) :
    Tendsto (fun n => b n * radius (z n)^(d-2) * ∑' j : ℕ,
      kernel (((j:ℝ)+1)*b n) (z n) * f n (((j:ℝ)+1)*b n / radius (z n)^2))
      atTop (𝓝 (∫ x in Set.Ioi (0:ℝ), normalProfile d x * g x)) := by
  let r := fun n => radius (z n)
  let h := fun n => width (b n) (r n)
  have he : ∀ᶠ n in atTop, 1 ≤ b n ∧ 0 < r n ∧ b n ≤ r n ^ 2 ∧ 0 < h n := by
    filter_upwards [hb.eventually (eventually_ge_atTop 1),
      hz.eventually (eventually_ge_atTop 1)] with n h1 h2
    have pb : 0 < b n := by linarith
    have h3 : Real.sqrt (b n) ≤ r n := (one_le_div (by positivity)).mp h2
    have pr : 0 < r n := lt_of_lt_of_le (by positivity) h3
    exact ⟨h1, pr, (Real.sqrt_le_iff.mp h3).2, by dsimp [h, width]; positivity⟩
  have h0 : Tendsto h atTop (𝓝 0) := by
    refine ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hz).inv_tendsto_atTop.congr' ?_
    filter_upwards [he] with n hn
    exact (normalize_width (r := r n) (lt_of_lt_of_le zero_lt_one hn.1)).symm
  have hp : ∀ᶠ n in atTop, 0 < h n := he.mono fun _ hn => hn.2.2.2
  have hr : Tendsto (fun n => radius (z n)^2) atTop atTop :=
    tendsto_atTop_mono' atTop (he.mono fun _ hn => hn.2.2.1) hb
  let F := fun n x => r n ^ d * kernel (r n^2*x) (z n) * f n x
  let D := fun x => Real.exp d * envelope d x * 1
  have hD : IntegrableOn D (Set.Ioi 0) :=
    ((envelope_integrable hd).const_mul _).mul_const _
  have hbound : ∀ᶠ n in atTop, ∀ x : ℝ, 0 < x → |F n (HeatMesh.right (h n) x)| ≤ D x := by
    filter_upwards [he] with n hn
    intro x hx
    have hy := HeatMesh.lt_right hn.2.2.2 hx
    have ht := step_scale hn.1 hn.2.1 hx
    have hnn := kernel_nn (lt_of_lt_of_le zero_lt_one ht).le (z n)
    dsimp only [F, D]
    rw [abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hn.2.1.le d) hnn)]
    exact mul_le_mul (scaled_bound _ hn.2.1 hx hy.le ht) (hm _ _) (abs_nonneg _)
      (by unfold envelope; positivity)
  have hlim : ∀ x : ℝ, 0 < x → Tendsto (fun n => F n (HeatMesh.right (h n) x))
      atTop (𝓝 (normalProfile d x * g x)) := by
    intro x hx
    have hy := HeatMesh.tendsto_right h0 hp hx
    refine (scaled_limit hx hy hr ?_).mul (hf hr hx hy)
    filter_upwards [he] with n hn
    exact ⟨hn.2.1, hx.trans (HeatMesh.lt_right hn.2.2.2 hx), step_scale hn.1 hn.2.1 hx⟩
  refine (HeatMesh.tendsto_mesh h0 hp hD hbound hlim).congr' ?_
  filter_upwards [he] with n hn
  have hrn := hn.2.1
  have hfac : h n * r n ^ d = b n * r n ^ (d-2) := by
    dsimp [h, width]
    rw [show r n ^ d = r n^(d-2) * r n^2 by rw [← pow_add, Nat.sub_add_cancel (by omega)]]
    field_simp
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have heq : h n * ((j:ℝ)+1) = ((j:ℝ)+1)*b n / r n ^ 2 := by dsimp [h, width]; ring
  have ht : r n^2 * (h n * ((j:ℝ)+1)) = ((j:ℝ)+1)*b n := by
    rw [heq, mul_div_cancel₀ _ (by positivity)]
  dsimp only [F]
  rw [ht, heq, ← mul_assoc, ← mul_assoc, hfac, mul_assoc (b n * r n ^ (d-2))]

end DistantBridge
end
