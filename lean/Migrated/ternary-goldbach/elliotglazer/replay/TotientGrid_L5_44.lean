import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_27
import TotientGrid_L4_55
import TotientGrid_L4_56
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell775 : Covered 775 776 := singleton (i := 775) (by rw [show 2*775 = 1550 by decide, phi1550]; decide +kernel)
theorem phi1552 : Nat.totient 1552 = 768 := step (p := 2) (m := 776) (by decide +kernel) (by decide) phi776 (by decide +kernel)
theorem cell777 : Covered 777 778 := singleton (i := 777) (by rw [show 2*777 = 1554 by decide, phi1554]; decide +kernel)
theorem cell782 : Covered 782 783 := singleton (i := 782) (by rw [show 2*782 = 1564 by decide, phi1564]; decide +kernel)
theorem phi1566 : Nat.totient 1566 = 504 := step (p := 2) (m := 783) (by decide +kernel) (by decide) phi783 (by decide +kernel)
theorem cell786 : Covered 786 787 := singleton (i := 786) (by rw [show 2*786 = 1572 by decide, phi1572]; decide +kernel)
theorem cell788 : Covered 788 789 := singleton (i := 788) (by rw [show 2*788 = 1576 by decide, phi1576]; decide +kernel)
theorem cell790 : Covered 790 791 := singleton (i := 790) (by rw [show 2*790 = 1580 by decide, phi1580]; decide +kernel)
end GoldbachEnergy
