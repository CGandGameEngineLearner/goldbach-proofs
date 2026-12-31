-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.Background.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.SelbergMembership
def ig (μ : Multiset ℂ) (s : ℂ) : ℂ := (μ.map fun x => (Gammaℝ (s + x))⁻¹).prod
end GeneralLinearForms.SelbergMembership
