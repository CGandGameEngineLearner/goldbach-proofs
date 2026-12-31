-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.LanglandsGroup.HardSubspaces.Separating
import GaussianModel.MaassForms.HardSubspace.Main

namespace LanglandsGroupTheory.Hard
open GaussianFoundations GaussianFoundations.Integers Maass Filter
open Maass.HardSubspace₂ (Separating)

variable {L L' : Lin} [World L] [World L']

theorem of_fields {τ} (W : AllFields τ L) (sep : Separating (Neutral : Class L)) : Hard (constants L) :=
  of_separating sep (hasPackings le_rfl) (Maass.HardSubspace₂.halves W.rat)

end LanglandsGroupTheory.Hard
