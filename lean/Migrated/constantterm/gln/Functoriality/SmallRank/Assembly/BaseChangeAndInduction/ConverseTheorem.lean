-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.Statement
import Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.BohrMean
import Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.InvariantFamilies
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.HeckeExponents
import Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.GaussianFunctionalEquation02
import Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.WhittakerBounds
import Functoriality.SmallRank.LFunctions.TateThesis.HeckeCharacters
import Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.WhittakerFamily
import Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.ConverseTheoremClasses
section
namespace BaseChangeAndInduction
theorem converseTheorem_of_hypotheses (hs : UnitaryConverseTheorem.LeviDiscreteSpectrumComponents) (ha : UnitaryConverseTheorem.ExistsCuspidalRealisation₂) (hb : UnitaryConverseTheorem.HeckeRelationsLocalMaps₂) (hA : Cp.WhittakerSeriesConverges) (hB : Cp.WhittakerSeriesLowerUnipotentInvariant) (hF : Cp.WhittakerSpanIsLocalFamily)
    (hE : Cp.ClassE) : CPS2 :=
  cogdell_piatetski_shapiro_rank_two_of_automorphy hs ha hb (Cp.automorphicFamily_of_convergence_of_invariance hA hB) (Cp.nzD hA hF) hF hE
theorem converseTheorem_of_parts (hA : Cp.WhittakerSeriesConverges) (hB : Cp.WhittakerSeriesLowerUnipotentInvariant) (hF : Cp.WhittakerSpanIsLocalFamily) (hE : Cp.ClassE) : CPS2 :=
  converseTheorem_of_hypotheses UnitaryConverseTheorem.tSpec UnitaryConverseTheorem.existsCuspidalRealisation UnitaryConverseTheorem.heckeRelationsLocalMaps hA hB hF hE
end BaseChangeAndInduction
end
section
namespace BaseChangeAndInduction.Main
theorem converseTheorem_holds : CPS2 := BaseChangeAndInduction.converseTheorem_of_parts (Cp.whittakerSeriesConverges_of_localFamily AutomorphicTensorProduct.whittaker_local_family_holds) (Cp.lowB tate_thesis_unitary_hecke AutomorphicTensorProduct.whittaker_local_family_holds) AutomorphicTensorProduct.whittaker_local_family_holds AutomorphicTensorProduct.classe
end BaseChangeAndInduction.Main
end
