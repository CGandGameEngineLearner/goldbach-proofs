import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_23
import TotientGrid_L3_24
import TotientGrid_L3_45
import TotientGrid_L3_46
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1276 : Nat.totient 1276 = 560 := step (p := 2) (m := 638) (by decide +kernel) (by decide) phi638 (by decide +kernel)
theorem phi1278 : Nat.totient 1278 = 420 := step (p := 2) (m := 639) (by decide +kernel) (by decide) phi639 (by decide +kernel)
theorem phi1284 : Nat.totient 1284 = 424 := step (p := 2) (m := 642) (by decide +kernel) (by decide) phi642 (by decide +kernel)
theorem phi1290 : Nat.totient 1290 = 336 := step (p := 2) (m := 645) (by decide +kernel) (by decide) phi645 (by decide +kernel)
theorem phi1292 : Nat.totient 1292 = 576 := step (p := 2) (m := 646) (by decide +kernel) (by decide) phi646 (by decide +kernel)
theorem cell649 : Covered 649 650 := singleton (i := 649) (by rw [show 2*649 = 1298 by decide, phi1298]; decide +kernel)
theorem phi1302 : Nat.totient 1302 = 360 := step (p := 2) (m := 651) (by decide +kernel) (by decide) phi651 (by decide +kernel)
theorem phi1304 : Nat.totient 1304 = 648 := step (p := 2) (m := 652) (by decide +kernel) (by decide) phi652 (by decide +kernel)
end GoldbachEnergy
