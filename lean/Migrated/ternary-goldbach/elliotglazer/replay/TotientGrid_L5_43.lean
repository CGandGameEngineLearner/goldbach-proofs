import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_27
import TotientGrid_L4_54
import TotientGrid_L4_55
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell759 : Covered 759 760 := singleton (i := 759) (by rw [show 2*759 = 1518 by decide, phi1518]; decide +kernel)
theorem cell762 : Covered 762 763 := singleton (i := 762) (by rw [show 2*762 = 1524 by decide, phi1524]; decide +kernel)
theorem cell764 : Covered 764 765 := singleton (i := 764) (by rw [show 2*764 = 1528 by decide, phi1528]; decide +kernel)
theorem phi1530 : Nat.totient 1530 = 384 := step (p := 2) (m := 765) (by decide +kernel) (by decide) phi765 (by decide +kernel)
theorem grid766x768 : Covered 766 768 := pair cell766 cell767
theorem phi1540 : Nat.totient 1540 = 480 := step (p := 2) (m := 770) (by decide +kernel) (by decide) phi770 (by decide +kernel)
theorem cell772 : Covered 772 773 := singleton (i := 772) (by rw [show 2*772 = 1544 by decide, phi1544]; decide +kernel)
theorem phi1548 : Nat.totient 1548 = 504 := step (p := 2) (m := 774) (by decide +kernel) (by decide) phi774 (by decide +kernel)
end GoldbachEnergy
