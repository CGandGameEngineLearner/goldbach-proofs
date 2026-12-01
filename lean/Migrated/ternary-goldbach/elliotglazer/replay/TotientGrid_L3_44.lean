import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_10
import TotientGrid_L2_15
import TotientGrid_L2_16
import TotientGrid_L2_29
import TotientGrid_L2_30
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1228 : Nat.totient 1228 = 612 := step (p := 2) (m := 614) (by decide +kernel) (by decide) phi614 (by decide +kernel)
theorem phi615 : Nat.totient 615 = 320 := step (p := 3) (m := 205) (by decide +kernel) (by decide) phi205 (by decide +kernel)
theorem cell617 : Covered 617 618 := singleton (i := 617) (by rw [show 2*617 = 1234 by decide, phi1234]; decide +kernel)
theorem cell619 : Covered 619 620 := singleton (i := 619) (by rw [show 2*619 = 1238 by decide, phi1238]; decide +kernel)
theorem phi1244 : Nat.totient 1244 = 620 := step (p := 2) (m := 622) (by decide +kernel) (by decide) phi622 (by decide +kernel)
theorem phi1246 : Nat.totient 1246 = 528 := step (p := 2) (m := 623) (by decide +kernel) (by decide) phi623 (by decide +kernel)
theorem phi1252 : Nat.totient 1252 = 624 := step (p := 2) (m := 626) (by decide +kernel) (by decide) phi626 (by decide +kernel)
theorem phi627 : Nat.totient 627 = 360 := step (p := 3) (m := 209) (by decide +kernel) (by decide) phi209 (by decide +kernel)
end GoldbachEnergy
