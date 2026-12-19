module

public import EHP.HypergeometricBoundaryLimit

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal

namespace EHP

theorem hypergeometricSquareSeries_scaled_limit (a : ℝ) (ha : 1 / 2 < a) (ha1 : a < 1) :
    Tendsto (fun u : ℝ => (1 - u) ^ (2 * a - 1) * (hypergeometricSquareSeries a u).toReal)
      (𝓝[<] 1) (𝓝 (Real.Gamma (2 * a - 1) / Real.Gamma a ^ 2)) := by
  have hp : Tendsto (fun u : ℝ => (1 - u) ^ (2 * a - 1)) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ => (1 - u) ^ (2 * a - 1)) 1 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by linarith))
    simpa only [sub_self, Real.zero_rpow (by linarith : 2 * a - 1 ≠ 0)] using
      hc.tendsto.mono_left (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  have H := (hp.mul (hypergeometricSquareSeries_finite_part a ha ha1)).add_const
    (Real.Gamma (2 * a - 1) / Real.Gamma a ^ 2)
  simp only [zero_mul, zero_add] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hcancel : (1 - u) ^ (2 * a - 1) * (1 - u) ^ (1 - 2 * a) = 1 := by
    rw [← Real.rpow_add (sub_pos.mpr hu), show (2 * a - 1) + (1 - 2 * a) = 0 by ring,
      Real.rpow_zero]
  rw [mul_sub, ← mul_assoc, hcancel, one_mul, sub_add_cancel]

theorem square_tendsto_one_left :
    Tendsto (fun r : ℝ => r ^ 2) (𝓝[<] 1) (𝓝[<] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (fun r : ℝ => r ^ 2) := by fun_prop
    simpa only [one_pow] using (hc.tendsto (1 : ℝ)).mono_left
      (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r hr hr0
    change r ^ 2 < 1
    nlinarith [show r < 1 from hr]

theorem degree_hypergeometric_parameter (n : ℕ) (hn : 2 ≤ n) :
    1 / 2 < ((n : ℝ) + 1) / (2 * n) ∧
    ((n : ℝ) + 1) / (2 * n) < 1 ∧
    2 * (((n : ℝ) + 1) / (2 * n)) - 1 = (n : ℝ)⁻¹ := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  refine ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith),
    (div_lt_one (by positivity)).mpr (by linarith), ?_⟩
  field_simp
  ring

end EHP
