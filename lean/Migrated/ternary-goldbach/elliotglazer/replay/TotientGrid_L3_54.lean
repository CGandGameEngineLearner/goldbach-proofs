import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_19
import TotientGrid_L2_36
import TotientGrid_L2_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell761 : Covered 761 762 := singleton (i := 761) (by rw [show 2*761 = 1522 by decide, phi1522]; decide +kernel)
theorem phi1526 : Nat.totient 1526 = 648 := step (p := 2) (m := 763) (by decide +kernel) (by decide) phi763 (by decide +kernel)
theorem phi1532 : Nat.totient 1532 = 764 := step (p := 2) (m := 766) (by decide +kernel) (by decide) phi766 (by decide +kernel)
theorem phi1534 : Nat.totient 1534 = 696 := step (p := 2) (m := 767) (by decide +kernel) (by decide) phi767 (by decide +kernel)
theorem cell769 : Covered 769 770 := singleton (i := 769) (by rw [show 2*769 = 1538 by decide, phi1538]; decide +kernel)
theorem phi1542 : Nat.totient 1542 = 512 := step (p := 2) (m := 771) (by decide +kernel) (by decide) phi771 (by decide +kernel)
theorem cell773 : Covered 773 774 := singleton (i := 773) (by rw [show 2*773 = 1546 by decide, phi1546]; decide +kernel)
theorem phi775 : Nat.totient 775 = 600 := step (p := 5) (m := 155) (by decide +kernel) (by decide) phi155 (by decide +kernel)
end GoldbachEnergy
