module

public import EHP.Deformation.PowerModelSeries
public import EHP.Deformation.MassBalance
public import EHP.HypergeometricScaling

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal

namespace EHP

theorem modelCoefficientMass_eq_hypergeometric (n : ℕ) (r : ℝ) :
    modelCoefficientMass n r = ENNReal.ofReal (2 * Real.pi) *
      hypergeometricSquareSeries (((n : ℝ) + 1) / (2 * n)) (r ^ 2) := by
  rw [modelCoefficientMass, hypergeometricSquareSeries, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  have hpow : 0 ≤ r ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg r) k
  rw [← ENNReal.ofReal_mul hpow,
    ← ENNReal.ofReal_mul Real.two_pi_pos.le]
  unfold modelSourceCoefficient pochhammerCoefficient
  congr 1
  rw [← pow_mul]
  ring

theorem power_model_length_hypergeometric (n : ℕ) (hn : 2 ≤ n)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    length (X ^ n - C (r : ℂ)) = ENNReal.ofReal
      (2 * Real.pi * ((1 - r ^ 2) ^ ((n : ℝ)⁻¹) *
        (hypergeometricSquareSeries (((n : ℝ) + 1) / (2 * n)) (r ^ 2)).toReal)) := by
  obtain ⟨ha, ha1, hx⟩ := degree_hypergeometric_parameter n hn
  have hf := hypergeometricSquareSeries_finite (((n : ℝ) + 1) / (2 * n)) (r ^ 2)
    (by linarith) ha1 (sq_nonneg _) (by nlinarith)
  rw [power_model_length_series n hn r hr hr1]
  change ENNReal.ofReal ((1 - r ^ 2) ^ ((n : ℝ)⁻¹)) * modelCoefficientMass n r = _
  rw [modelCoefficientMass_eq_hypergeometric, ← ENNReal.ofReal_toReal hf,
    ← ENNReal.ofReal_mul Real.two_pi_pos.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by nlinarith : 0 ≤ 1 - r ^ 2) _)]
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 1
  ring

theorem continuous_length_power_sub_real (n : ℕ) (hn : 0 < n) :
    Continuous (fun r : ℝ => length (X ^ n - C (r : ℂ))) := by
  apply continuousOn_univ.mp
  apply continuousOn_length_of_coefficients _ univ n hn
  · intro r hr
    exact monic_X_pow_sub_C _ hn.ne'
  · intro r hr
    exact natDegree_X_pow_sub_C (r : ℂ)
  · intro j
    simp only [coeff_sub, coeff_C]
    split_ifs <;> fun_prop

/-- The model length is identified with its classical gamma value using
the actual Hausdorff length, the power-model flow, and boundary continuity. -/
theorem length_model_gamma (n : ℕ) (hn : 2 ≤ n) :
    length (model n) = ENNReal.ofReal
      (2 * Real.pi * (Real.Gamma ((n : ℝ)⁻¹) /
        Real.Gamma (((n : ℝ) + 1) / (2 * n)) ^ 2)) := by
  obtain ⟨ha, ha1, hx⟩ := degree_hypergeometric_parameter n hn
  have H := (hypergeometricSquareSeries_scaled_limit (((n : ℝ) + 1) / (2 * n)) ha ha1).comp
    square_tendsto_one_left
  simp only [Function.comp_def, hx] at H
  have H' := ENNReal.tendsto_ofReal (H.const_mul (2 * Real.pi))
  have hL : Tendsto (fun r : ℝ => length (X ^ n - C (r : ℂ))) (𝓝[<] 1)
      (𝓝 (length (model n))) := by
    simpa only [ofReal_one, C_1, model] using
      (continuous_length_power_sub_real n (by omega) |>.tendsto 1).mono_left
        (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  apply tendsto_nhds_unique hL
  apply H'.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r hr hr0
  exact (power_model_length_hypergeometric n hn r hr0 hr).symm

end EHP
