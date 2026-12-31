-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.EveryPlace.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.SatakeSystemBackground
abbrev Sys (k : Type) [Field k] [NumberField k] : Type := Pl k → Multiset ℂ
variable {k : Type} [Field k] [NumberField k]
def ch (e : Pl k → ℂ) : Sys k := fun v => {e v}
end GeneralLinearForms.SatakeSystemBackground
