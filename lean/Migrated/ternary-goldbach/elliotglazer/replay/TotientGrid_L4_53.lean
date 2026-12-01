import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_27
import TotientGrid_L3_52
import TotientGrid_L3_53
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1482 : Nat.totient 1482 = 432 := step (p := 2) (m := 741) (by decide +kernel) (by decide) phi741 (by decide +kernel)
theorem phi1484 : Nat.totient 1484 = 624 := step (p := 2) (m := 742) (by decide +kernel) (by decide) phi742 (by decide +kernel)
theorem cell745 : Covered 745 746 := singleton (i := 745) (by rw [show 2*745 = 1490 by decide, phi1490]; decide +kernel)
theorem cell746 : Covered 746 747 := singleton (i := 746) (by rw [show 2*746 = 1492 by decide, phi1492]; decide +kernel)
theorem phi1494 : Nat.totient 1494 = 492 := step (p := 2) (m := 747) (by decide +kernel) (by decide) phi747 (by decide +kernel)
theorem cell749 : Covered 749 750 := singleton (i := 749) (by rw [show 2*749 = 1498 by decide, phi1498]; decide +kernel)
theorem cell753 : Covered 753 754 := singleton (i := 753) (by rw [show 2*753 = 1506 by decide, phi1506]; decide +kernel)
theorem phi1508 : Nat.totient 1508 = 672 := step (p := 2) (m := 754) (by decide +kernel) (by decide) phi754 (by decide +kernel)
end GoldbachEnergy
