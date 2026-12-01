import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_11
import TotientGrid_L2_30
import TotientGrid_L2_31
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell643 : Covered 643 644 := singleton (i := 643) (by rw [show 2*643 = 1286 by decide, phi1286]; decide +kernel)
theorem phi645 : Nat.totient 645 = 336 := step (p := 3) (m := 215) (by decide +kernel) (by decide) phi215 (by decide +kernel)
theorem cell647 : Covered 647 648 := singleton (i := 647) (by rw [show 2*647 = 1294 by decide, phi1294]; decide +kernel)
theorem phi1298 : Nat.totient 1298 = 580 := step (p := 2) (m := 649) (by decide +kernel) (by decide) phi649 (by decide +kernel)
theorem phi651 : Nat.totient 651 = 360 := step (p := 3) (m := 217) (by decide +kernel) (by decide) phi217 (by decide +kernel)
theorem cell653 : Covered 653 654 := singleton (i := 653) (by rw [show 2*653 = 1306 by decide, phi1306]; decide +kernel)
theorem phi1310 : Nat.totient 1310 = 520 := step (p := 2) (m := 655) (by decide +kernel) (by decide) phi655 (by decide +kernel)
theorem phi657 : Nat.totient 657 = 432 := step (p := 3) (m := 219) (by decide +kernel) (by decide) phi219 (by decide +kernel)
end GoldbachEnergy
