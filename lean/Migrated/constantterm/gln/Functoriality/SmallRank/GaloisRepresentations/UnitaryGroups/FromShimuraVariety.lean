-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.TwistedInvolution
import Functoriality.SmallRank.PadicGroups.ParahoricTrace.Main
import Functoriality.SmallRank.PadicGroups.ParahoricTrace.LeviDoubleCosets
import Functoriality.SmallRank.PadicGroups.ParahoricTrace.MiddleLattice
import Functoriality.SmallRank.PadicGroups.ParahoricTrace.ParahoricCells
import Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.CharacterExtension
namespace UnitarySimilitudeShimura
theorem parahoricToSphericalLevel' : ParahoricToSphericalLevelPos := ParahoricTrace₂.glue stSoft ParahoricTrace₂.l1 ParahoricTrace₂.l2' (ParahoricTrace₂.l3' ParahoricTrace₂.l1)
theorem galoisRepWeightZeroUnitary_of_shimuraVariety₂ (hc : HasCoh) (hs : ShVar) : GaloisRepWeightZeroUnitary := galoisRepWeightZeroUnitary_of_parahoricToSpherical parahoricToSphericalLevel' (eExt stSoft) hc hs
end UnitarySimilitudeShimura
