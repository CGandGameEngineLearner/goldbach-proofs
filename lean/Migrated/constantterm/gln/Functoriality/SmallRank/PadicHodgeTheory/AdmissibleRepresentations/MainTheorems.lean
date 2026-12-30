-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents

namespace PadicHodge
theorem weilDeligneProperties_holds (p : ℕ) [Fact p.Prime] : T.WeilDeligneProperties p := weilDeligne_laws
theorem padicHodgeFacts_holds : AutomorphicRepresentationsGL.PadicHodgeFacts := padicHodgeFacts_of_weilDeligneProperties local_admissibility_laws weilDeligneProperties_holds
end PadicHodge
