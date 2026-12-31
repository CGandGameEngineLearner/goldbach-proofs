-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.EulerProductSize
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.GammaFactors.PolynomialFactorisation

open Filter Complex RamanujanSelberg GeneralLinearForms.B.euler GeneralLinearForms.SelbergMembership
open GeneralLinearForms.Proofs₂.GammaFactorReduction (ginv)

noncomputable section
namespace GeneralLinearForms.B.ratio

theorem ig_eq_prod_mul_ig_add_two (μ : Multiset ℂ) (s : ℂ) : ig μ s = (μ.map fun m => (s + m) / (2 * Real.pi)).prod * ig μ (s + 2) := by
  simp only [ig, ← Multiset.prod_map_mul, add_right_comm s 2, ← ginv]

end GeneralLinearForms.B.ratio
open GeneralLinearForms.B.ratio

