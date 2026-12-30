-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.CharacterDatum
import Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.HeckeCharacterSums
import Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.AsaiProductBound
import Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.IsobaricNiceness
import Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
namespace UnitaryConverseTheorem
theorem nonVan (I : AutomorphicTensorProduct.In) (F : AutomorphicTensorProduct.Fl) (hU : UnitaryLift.UnramifiedCMComparison) (h : UnitaryLift.NonVan0) : AutomorphicTensorProduct.NonVan :=
  N.tNV I hU h N.exists_characterDatum (N.tNA hU N.avg' (N.tChr I F hU)) (N.tNB I AutomorphicTensorProduct.genericClassSegments_holds AutomorphicTensorProduct.segmentPairLFactors_holds AutomorphicTensorProduct.irreducibleProductProperties_holds)
end UnitaryConverseTheorem
