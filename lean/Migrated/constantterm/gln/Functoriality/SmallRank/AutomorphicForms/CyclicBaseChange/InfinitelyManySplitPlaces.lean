-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.SplittingCriterion
import Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SphericalComponents
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
theorem splitInf : SplitInf := fun _ _ _ _ _ _ _ C => BaseChangeAndInduction.splInf C
end BaseChangeAndInduction.QuadraticBaseChangeDatum
