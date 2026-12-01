import Totient
import TotientGrid_L0_0
import TotientGrid_L1_13
import TotientGrid_L1_14
import TotientGrid_L1_2
import TotientGrid_L1_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi597 : Nat.totient 597 = 396 := step (p := 3) (m := 199) (by decide +kernel) (by decide) phi199 (by decide +kernel)
theorem phi1198 : Nat.totient 1198 = 598 := step (p := 2) (m := 599) (by decide +kernel) (by decide) phi599 (by decide +kernel)
theorem phi1202 : Nat.totient 1202 = 600 := step (p := 2) (m := 601) (by decide +kernel) (by decide) phi601 (by decide +kernel)
theorem phi1214 : Nat.totient 1214 = 606 := step (p := 2) (m := 607) (by decide +kernel) (by decide) phi607 (by decide +kernel)
theorem phi611 : Nat.totient 611 = 552 := step (p := 13) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem phi1226 : Nat.totient 1226 = 612 := step (p := 2) (m := 613) (by decide +kernel) (by decide) phi613 (by decide +kernel)
theorem phi1234 : Nat.totient 1234 = 616 := step (p := 2) (m := 617) (by decide +kernel) (by decide) phi617 (by decide +kernel)
theorem phi1238 : Nat.totient 1238 = 618 := step (p := 2) (m := 619) (by decide +kernel) (by decide) phi619 (by decide +kernel)
end GoldbachEnergy
