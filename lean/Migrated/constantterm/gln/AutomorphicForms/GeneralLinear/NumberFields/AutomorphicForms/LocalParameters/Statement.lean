-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.StepStatements
import GaussianModel.QuaternionForms.Statement.Factors
import GaussianModel.QuaternionForms.Ramification.LocalFields.Inertia
import GaussianModel.QuaternionForms.Statement.WeilMeasure
import GaussianModel.LanglandsGroup.PrimeLabels.Defs
import GaussianModel.LanglandsGroup.Models.Defs

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open GaussianFoundations.Lie (S3)
open GaussianFoundations.Motives (Qbar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements

instance factPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
instance compactInertia (p : Nat.Primes) : CompactSpace (WeilGroup.inertia p) := isCompact_iff_compactSpace.1 QuaternionForms.Local.Fields.isCompact_inertia

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
abbrev LG (p : Nat.Primes) := WeilGroup p × S3
def sp (Q : ℝ) (j : ℕ) (c : S3) (z : ℂ) : ℂ := (z / ‖z‖) ^ j * spinChar ⌊-2 * Real.logb Q ‖z‖⌋₊ c
def HasHalfIntegralWeights (Q : ℝ) (β : Multiset ℂ) : Prop := ∀ z ∈ β, ∃ n : ℕ, ‖z‖ = Q ^ (-(n : ℝ) / 2)
end GeneralLinearForms.Local
