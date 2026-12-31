-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField

open Complex Filter Topology
open scoped ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements

theorem st_diff {F : ℂ → ℂ} (h : Differentiable ℂ F) : Differentiable ℂ (st F) := fun s => by
  have := (h (conj s)).conj_conj
  rw [conj_conj] at this
  exact this

end GeneralLinearForms.LanglandsGroupStatements
