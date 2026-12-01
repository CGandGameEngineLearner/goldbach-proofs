import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_15
import TotientGrid_L3_23
import TotientGrid_L3_43
import TotientGrid_L3_44
import TotientGrid_L3_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell611 : Covered 611 612 := singleton (i := 611) (by rw [show 2*611 = 1222 by decide, phi1222]; decide +kernel)
theorem cell614 : Covered 614 615 := singleton (i := 614) (by rw [show 2*614 = 1228 by decide, phi1228]; decide +kernel)
theorem phi1230 : Nat.totient 1230 = 320 := step (p := 2) (m := 615) (by decide +kernel) (by decide) phi615 (by decide +kernel)
theorem phi1236 : Nat.totient 1236 = 408 := step (p := 2) (m := 618) (by decide +kernel) (by decide) phi618 (by decide +kernel)
theorem phi621 : Nat.totient 621 = 396 := step (p := 3) (m := 207) (by decide +kernel) (by decide) phi207 (by decide +kernel)
theorem cell622 : Covered 622 623 := singleton (i := 622) (by rw [show 2*622 = 1244 by decide, phi1244]; decide +kernel)
theorem cell623 : Covered 623 624 := singleton (i := 623) (by rw [show 2*623 = 1246 by decide, phi1246]; decide +kernel)
theorem phi625 : Nat.totient 625 = 500 := step (p := 5) (m := 125) (by decide +kernel) (by decide) phi125 (by decide +kernel)
end GoldbachEnergy
