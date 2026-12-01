import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_49
import TotientGrid_L4_50
import TotientGrid_L5_19
import TotientGrid_L5_20
import TotientGrid_L5_39
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1376 : Nat.totient 1376 = 672 := step (p := 2) (m := 688) (by decide +kernel) (by decide) phi688 (by decide +kernel)
theorem cell690 : Covered 690 691 := singleton (i := 690) (by rw [show 2*690 = 1380 by decide, phi1380]; decide +kernel)
theorem grid691x693 : Covered 691 693 := pair cell691 cell692
theorem cell693 : Covered 693 694 := singleton (i := 693) (by rw [show 2*693 = 1386 by decide, phi1386]; decide +kernel)
theorem phi1392 : Nat.totient 1392 = 448 := step (p := 2) (m := 696) (by decide +kernel) (by decide) phi696 (by decide +kernel)
theorem grid697x700 : Covered 697 700 := pair cell697 grid698x700
theorem phi1400 : Nat.totient 1400 = 480 := step (p := 2) (m := 700) (by decide +kernel) (by decide) phi700 (by decide +kernel)
theorem phi1404 : Nat.totient 1404 = 432 := step (p := 2) (m := 702) (by decide +kernel) (by decide) phi702 (by decide +kernel)
end GoldbachEnergy
