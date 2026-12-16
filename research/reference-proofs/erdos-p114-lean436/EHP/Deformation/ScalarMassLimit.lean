module

public import EHP.ModelLengthGamma
public import EHP.Deformation.BoundaryMass

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace EHP

theorem scalarMassRemainder_eq_real (n : ℕ) (hn : 2 ≤ n)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    scalarMassRemainder n r = ENNReal.ofReal ((-2 * Real.pi) *
      ((hypergeometricSquareSeries (((n : ℝ) + 1) / (2 * n)) (r ^ 2)).toReal -
        (1 - r ^ 2) ^ (-(n : ℝ)⁻¹) *
          (Real.Gamma ((n : ℝ)⁻¹) / Real.Gamma (((n : ℝ) + 1) / (2 * n)) ^ 2))) := by
  obtain ⟨ha, ha1, hx⟩ := degree_hypergeometric_parameter n hn
  have hf := hypergeometricSquareSeries_finite (((n : ℝ) + 1) / (2 * n)) (r ^ 2)
    (by linarith) ha1 (sq_nonneg _) (by nlinarith)
  rw [scalarMassRemainder, length_model_gamma n hn, modelCoefficientMass_eq_hypergeometric]
  conv_lhs =>
    rhs
    rw [← ENNReal.ofReal_toReal hf]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by nlinarith : 0 ≤ 1 - r ^ 2) _),
    ← ENNReal.ofReal_mul Real.two_pi_pos.le,
    ← ENNReal.ofReal_sub _ (mul_nonneg Real.two_pi_pos.le ENNReal.toReal_nonneg)]
  congr 1
  ring

theorem scalarMassRemainder_limit (n : ℕ) (hn : 2 ≤ n) :
    Tendsto (scalarMassRemainder n) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal ((-2 * Real.pi) *
        (Real.Gamma (-(n : ℝ)⁻¹) / Real.Gamma (1 - ((n : ℝ) + 1) / (2 * n)) ^ 2)))) := by
  obtain ⟨ha, ha1, hx⟩ := degree_hypergeometric_parameter n hn
  have hy : 1 - 2 * (((n : ℝ) + 1) / (2 * n)) = -(n : ℝ)⁻¹ := by linarith
  have H := (hypergeometricSquareSeries_finite_part (((n : ℝ) + 1) / (2 * n)) ha ha1).comp
    square_tendsto_one_left
  simp only [Function.comp_def, hx, hy] at H
  have H' := ENNReal.tendsto_ofReal (H.const_mul (-2 * Real.pi))
  apply H'.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r hr hr0
  exact (scalarMassRemainder_eq_real n hn r hr0 hr).symm

/-- The mass inequality with its scalar limit discharged. All length,
coefficient-energy, and line-deficit terms have their geometric definitions. -/
theorem mobius_boundary_mass (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1) :
    length (F 0) +
      (∑' k : ℕ, ENNReal.ofReal
        (sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) (k + 1))) +
      (∫⁻ ξ, boundaryLineDeficit n F ξ ∂unitCircleProbability) ≤
        ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal ((-2 * Real.pi) *
          (Real.Gamma (-(n : ℝ)⁻¹) / Real.Gamma (1 - ((n : ℝ) + 1) / (2 * n)) ^ 2)) := by
  apply boundary_mass_with_length_of_scalar_limit n hn F hF hder hcv
  apply (scalarMassRemainder_limit n hn).comp
  exact tendsto_boundaryRadius.mono_right (nhdsWithin_mono 1 (fun _ h => h.2))

end EHP
