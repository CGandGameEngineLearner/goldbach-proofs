-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.Assembly.Lifts.UnitaryDiagonalisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂
def ps (j : ℕ) (a : Multiset ℂ) : ℂ := (a.map (· ^ j)).sum
theorem ps_add (j : ℕ) (a b : Multiset ℂ) : ps j (a + b) = ps j a + ps j b := by simp [ps]
end GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂
