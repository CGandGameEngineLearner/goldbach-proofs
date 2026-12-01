import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_24
import TotientGrid_L3_25
import TotientGrid_L3_47
import TotientGrid_L3_48
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1336 : Nat.totient 1336 = 664 := step (p := 2) (m := 668) (by decide +kernel) (by decide) phi668 (by decide +kernel)
theorem cell669 : Covered 669 670 := singleton (i := 669) (by rw [show 2*669 = 1338 by decide, phi1338]; decide +kernel)
theorem phi1340 : Nat.totient 1340 = 528 := step (p := 2) (m := 670) (by decide +kernel) (by decide) phi670 (by decide +kernel)
theorem cell671 : Covered 671 672 := singleton (i := 671) (by rw [show 2*671 = 1342 by decide, phi1342]; decide +kernel)
theorem cell674 : Covered 674 675 := singleton (i := 674) (by rw [show 2*674 = 1348 by decide, phi1348]; decide +kernel)
theorem phi1356 : Nat.totient 1356 = 448 := step (p := 2) (m := 678) (by decide +kernel) (by decide) phi678 (by decide +kernel)
theorem cell679 : Covered 679 680 := singleton (i := 679) (by rw [show 2*679 = 1358 by decide, phi1358]; decide +kernel)
theorem cell681 : Covered 681 682 := singleton (i := 681) (by rw [show 2*681 = 1362 by decide, phi1362]; decide +kernel)
end GoldbachEnergy
