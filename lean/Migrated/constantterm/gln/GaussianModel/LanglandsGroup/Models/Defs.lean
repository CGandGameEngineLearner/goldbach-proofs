import GaussianModel.Foundations.Integers.Basic
import GaussianModel.Foundations.Motives.Readings.Defs
import GaussianModel.MaassForms.AdicConstants.LargeMatrices.AllNumberFields
import GaussianModel.MaassForms.HardSubspace.Separating

namespace LanglandsGroupTheory
open GaussianFoundations Maass

structure Equipped (L : Lin) [World L] : Prop where
  matrices : ∃ τ : Scale, Nonempty (AllFields τ L)
  readings : Motives.HasReadings L
  separating : Maass.HardSubspace₂.Separating (Neutral : Class L)

end LanglandsGroupTheory
