-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.LFunctions.UnitaryConverse.LiftFromTypes
import Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Statement
namespace UnitaryConverseTheorem
theorem conv (hA : UnitaryLift.UnitaryLiftTheorem) (hUL : UnitaryBaseChange.ULiftK) (hDS : UnitaryWhittaker.ExistsGenericUnitaryRepLargeStepTwoConst) (hG : UnitaryWhittaker.EndGlob) (hP : UnitaryLift.StandardAdditiveCharacterExists) (hUE : UnitaryLift.UnramifiedCMComparison)
    (hF : UnitaryLift.UnitaryCuspFamilyBoundExists) (hLF : UnitaryLift.RankinSelbergLocalFactorProperties) (hLi : UnitaryLift.LocalFactorsLiftProperties) (hS : RankinSelbergTheory.Sha) : AutomorphicTensorProduct.Conv :=
  V.conv' hA hUL hDS hG hP hUE hF hLF hLi hS
theorem nonVan0 (h58 : UnitaryLift.Lemma58) (hUL : UnitaryBaseChange.ULiftK) (hDS : UnitaryWhittaker.ExistsGenericUnitaryRepLargeStepTwoConst) (hG : UnitaryWhittaker.EndGlob) (hP : UnitaryLift.StandardAdditiveCharacterExists)
    (hUE : UnitaryLift.UnramifiedCMComparison) (hF : UnitaryLift.UnitaryCuspFamilyBoundExists) (hLF : UnitaryLift.RankinSelbergLocalFactorProperties) (hLi : UnitaryLift.LocalFactorsLiftProperties) (hS : RankinSelbergTheory.Sha) : UnitaryLift.NonVan0 :=
  V.nonVan0' h58 hUL hDS hG hP hUE hF hLF hLi hS
end UnitaryConverseTheorem
