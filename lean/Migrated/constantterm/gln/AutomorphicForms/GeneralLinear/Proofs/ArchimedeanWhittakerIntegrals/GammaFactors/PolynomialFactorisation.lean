-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import Mathlib
open Complex

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorReduction
theorem ginv (z : ℂ) : (Gammaℝ z)⁻¹ = z / (2 * Real.pi) * (Gammaℝ (z + 2))⁻¹ := by
  by_cases hz : z = 0
  · simp [hz, Gammaℝ_def, Gamma_zero]
  rw [Gammaℝ_add_two hz]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  by_cases hG : Gammaℝ z = 0
  · simp [hG]
  field_simp

end GeneralLinearForms.Proofs₂.GammaFactorReduction
