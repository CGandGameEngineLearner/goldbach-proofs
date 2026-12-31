-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.EveryPlace.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements

abbrev Param (H : Type) [Group H] [TopologicalSpace H] (d : ℕ) : Type := H →ₜ* unitaryGroup (Fin d) ℂ
def primeDegree (v : Pl ℚ) : ℕ := ArithmeticFunction.cardFactors (Ideal.absNorm v.asIdeal)
end GeneralLinearForms.LanglandsGroupStatements
