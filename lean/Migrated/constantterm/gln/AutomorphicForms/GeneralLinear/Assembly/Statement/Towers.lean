-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.Assembly.Statement.RationalField

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground
def Schur {H : Type} [Group H] [TopologicalSpace H] {d : ℕ} (σ : Param H d) : Prop :=
  0 < d ∧ ∀ M : Matrix (Fin d) (Fin d) ℂ, (∀ g, Commute M (σ g).val) → ∃ c : ℂ, M = c • 1

end GeneralLinearForms.LanglandsGroupStatements
