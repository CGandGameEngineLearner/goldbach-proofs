import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_28
import TotientGrid_L3_54
import TotientGrid_L3_55
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell767 : Covered 767 768 := singleton (i := 767) (by rw [show 2*767 = 1534 by decide, phi1534]; decide +kernel)
theorem cell771 : Covered 771 772 := singleton (i := 771) (by rw [show 2*771 = 1542 by decide, phi1542]; decide +kernel)
theorem phi1544 : Nat.totient 1544 = 768 := step (p := 2) (m := 772) (by decide +kernel) (by decide) phi772 (by decide +kernel)
theorem phi1550 : Nat.totient 1550 = 600 := step (p := 2) (m := 775) (by decide +kernel) (by decide) phi775 (by decide +kernel)
theorem phi1554 : Nat.totient 1554 = 432 := step (p := 2) (m := 777) (by decide +kernel) (by decide) phi777 (by decide +kernel)
theorem cell778 : Covered 778 779 := singleton (i := 778) (by rw [show 2*778 = 1556 by decide, phi1556]; decide +kernel)
theorem cell779 : Covered 779 780 := singleton (i := 779) (by rw [show 2*779 = 1558 by decide, phi1558]; decide +kernel)
theorem cell781 : Covered 781 782 := singleton (i := 781) (by rw [show 2*781 = 1562 by decide, phi1562]; decide +kernel)
end GoldbachEnergy
