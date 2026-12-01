import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_48
import TotientGrid_L4_16
import TotientGrid_L4_23
import TotientGrid_L4_24
import TotientGrid_L4_47
import TotientGrid_L4_48
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell663 : Covered 663 664 := singleton (i := 663) (by rw [show 2*663 = 1326 by decide, phi1326]; decide +kernel)
theorem phi1328 : Nat.totient 1328 = 656 := step (p := 2) (m := 664) (by decide +kernel) (by decide) phi664 (by decide +kernel)
theorem cell665 : Covered 665 666 := singleton (i := 665) (by rw [show 2*665 = 1330 by decide, phi1330]; decide +kernel)
theorem phi1332 : Nat.totient 1332 = 432 := step (p := 2) (m := 666) (by decide +kernel) (by decide) phi666 (by decide +kernel)
theorem cell668 : Covered 668 669 := singleton (i := 668) (by rw [show 2*668 = 1336 by decide, phi1336]; decide +kernel)
theorem cell670 : Covered 670 671 := singleton (i := 670) (by rw [show 2*670 = 1340 by decide, phi1340]; decide +kernel)
theorem grid673x675 : Covered 673 675 := pair cell673 cell674
theorem phi675 : Nat.totient 675 = 360 := step (p := 3) (m := 225) (by decide +kernel) (by decide) phi225 (by decide +kernel)
end GoldbachEnergy
