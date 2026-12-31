-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Steps

open NumberField Filter RamanujanSelberg MeasureTheory
open GaussianFoundations LanglandsGroupTheory
open GaussianFoundations.Motives (Qbar)

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

theorem one_of (cr : St_cross) (c : ∀ (Z : Flow) (θ : Nat.Primes → Z) ι j κ S, Maps θ ι j κ S → RationalConductorFormula ι j) : One := fun L _ _ _ _ Z S h =>
  let ⟨ι, j, κ, Sp, m, e⟩ := cr L Z S h; ⟨ι, j, κ, Sp, m, c _ _ _ _ _ _ m, e⟩

end GeneralLinearForms.EpsilonFactors₂
