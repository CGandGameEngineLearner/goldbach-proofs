-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.AlmostFinite
import Functoriality.SmallRank.PadicHodgeTheory.ToricTower.PullbackCalculus

namespace PerfectRingCohomology
theorem almostFiniteness_holds (p : ℕ) [Fact p.Prime] : T.CohomologyAlmostFiniteness p := LP.pc1' AlmostQuasiCoherent.almostFin
end PerfectRingCohomology
