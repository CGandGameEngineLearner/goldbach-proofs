import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_53
import TotientGrid_L4_26
import TotientGrid_L4_53
import TotientGrid_L4_54
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1476 : Nat.totient 1476 = 480 := step (p := 2) (m := 738) (by decide +kernel) (by decide) phi738 (by decide +kernel)
theorem phi1480 : Nat.totient 1480 = 576 := step (p := 2) (m := 740) (by decide +kernel) (by decide) phi740 (by decide +kernel)
theorem cell741 : Covered 741 742 := singleton (i := 741) (by rw [show 2*741 = 1482 by decide, phi1482]; decide +kernel)
theorem cell742 : Covered 742 743 := singleton (i := 742) (by rw [show 2*742 = 1484 by decide, phi1484]; decide +kernel)
theorem cell747 : Covered 747 748 := singleton (i := 747) (by rw [show 2*747 = 1494 by decide, phi1494]; decide +kernel)
theorem phi1496 : Nat.totient 1496 = 640 := step (p := 2) (m := 748) (by decide +kernel) (by decide) phi748 (by decide +kernel)
theorem cell754 : Covered 754 755 := singleton (i := 754) (by rw [show 2*754 = 1508 by decide, phi1508]; decide +kernel)
theorem grid757x759 : Covered 757 759 := pair cell757 cell758
end GoldbachEnergy
