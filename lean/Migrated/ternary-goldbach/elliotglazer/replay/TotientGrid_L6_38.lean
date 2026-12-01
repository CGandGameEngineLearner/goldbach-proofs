import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_58
import TotientGrid_L4_58
import TotientGrid_L5_45
import TotientGrid_L5_46
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell808 : Covered 808 809 := singleton (i := 808) (by rw [show 2*808 = 1616 by decide, phi1616]; decide +kernel)
theorem cell812 : Covered 812 813 := singleton (i := 812) (by rw [show 2*812 = 1624 by decide, phi1624]; decide +kernel)
theorem grid814x816 : Covered 814 816 := pair cell814 cell815
theorem cell819 : Covered 819 820 := singleton (i := 819) (by rw [show 2*819 = 1638 by decide, phi1638]; decide +kernel)
theorem cell820 : Covered 820 821 := singleton (i := 820) (by rw [show 2*820 = 1640 by decide, phi1640]; decide +kernel)
theorem grid821x823 : Covered 821 823 := pair cell821 cell822
theorem cell824 : Covered 824 825 := singleton (i := 824) (by rw [show 2*824 = 1648 by decide, phi1648]; decide +kernel)
theorem cell825 : Covered 825 826 := singleton (i := 825) (by rw [show 2*825 = 1650 by decide, phi1650]; decide +kernel)
end GoldbachEnergy
