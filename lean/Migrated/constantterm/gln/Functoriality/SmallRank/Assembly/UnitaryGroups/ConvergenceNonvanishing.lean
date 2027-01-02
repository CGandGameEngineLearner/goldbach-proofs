-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.LFunctions.UnitaryConverse.AveragedIdentity
import Functoriality.SmallRank.LFunctions.UnitaryConverse.Main
import Functoriality.SmallRank.LFunctions.UnitaryConverse.FlathComponents
import Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.Main
import Functoriality.SmallRank.AutomorphicForms.UnitaryPoincareSeries.UnipotentIntegral
import Functoriality.SmallRank.AutomorphicForms.UnitaryPoincareSeries.Positivity
import Functoriality.SmallRank.AutomorphicForms.UnitaryPoincareSeries.TestFunctions
import Functoriality.SmallRank.AutomorphicForms.UnitaryLift.Main
import Functoriality.SmallRank.Assembly.UnitaryBaseChange.ZetaIntegralTheorems
import Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
namespace UnitaryConverseTheorem
theorem st36_holds : UnitarySeriesHypotheses := UnitaryWhittaker.zeta_integral_main_theorem_of_parts UnitaryLift.loc RankinSelbergTheory.Main.js t34 t35 (t36 (tLoc UnitaryLift.iwasawaPropertiesAll_holds UnitaryLift.ext))
theorem unitary_converse_theorem_and_lemmas : UnitaryLift.UnitaryLiftTheorem ∧ UnitaryLift.Lemma57 ∧ UnitaryLift.Lemma58 := main UnitaryLift.iwasawaPropertiesAll_holds UnitaryLift.ext UnitaryLift.tOK
  (UnitaryLift.pack (tComp UnitaryWhittaker.endGlob_all) (UnitaryWhittaker.tNV_all UnitaryLift.loc RankinSelbergTheory.Main.js)) (UnitaryWhittaker.unitaryZetaEquation_holds UnitaryLift.loc RankinSelbergTheory.Main.js) st36_holds
theorem convergence_of_unitaryLift (h : UnitaryBaseChange.ULiftK) : AutomorphicTensorProduct.Conv := conv unitary_converse_theorem_and_lemmas.1 h UnitaryWhittaker.existsGenericUnitaryRepLargeStep' UnitaryWhittaker.endGlob_all UnitaryLift.tPsi UnitaryLift.tUnrE
  (UnitaryLift.tFam' RankinSelbergTheory.Main.sha) UnitaryLift.tLF (UnitaryLift.lift RankinSelbergTheory.Main.sha RankinSelbergTheory.Main.fe RankinSelbergTheory.Main.h2) RankinSelbergTheory.Main.sha
theorem nonVanU (h : UnitaryBaseChange.ULiftK) (I : AutomorphicTensorProduct.In) (F : AutomorphicTensorProduct.Fl) : AutomorphicTensorProduct.NonVan := nonVan I F UnitaryLift.tUnrE
  (nonVan0 unitary_converse_theorem_and_lemmas.2.2 h UnitaryWhittaker.existsGenericUnitaryRepLargeStep' UnitaryWhittaker.endGlob_all UnitaryLift.tPsi UnitaryLift.tUnrE
    (UnitaryLift.tFam' RankinSelbergTheory.Main.sha) UnitaryLift.tLF (UnitaryLift.lift RankinSelbergTheory.Main.sha RankinSelbergTheory.Main.fe RankinSelbergTheory.Main.h2) RankinSelbergTheory.Main.sha)
end UnitaryConverseTheorem
