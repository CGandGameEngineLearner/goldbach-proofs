import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_57
import TotientGrid_L3_59
import TotientGrid_L5_46
import TotientGrid_L6_37
import TotientGrid_L6_39
import TotientGrid_L8_21
import TotientGrid_L8_22
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell800 : Covered 800 801 := singleton (i := 800) (by rw [show 2*800 = 1600 by decide, phi1600]; decide +kernel)
theorem grid805x810 : Covered 805 810 := pair grid805x807 grid807x810
theorem grid810x812 : Covered 810 812 := pair cell810 cell811
theorem grid816x819 : Covered 816 819 := pair cell816 grid817x819
theorem grid819x828 : Covered 819 828 := pair grid819x823 grid823x828
theorem grid828x832 : Covered 828 832 := pair grid828x830 grid830x832
theorem cell832 : Covered 832 833 := singleton (i := 832) (by rw [show 2*832 = 1664 by decide, phi1664]; decide +kernel)
theorem grid839x841 : Covered 839 841 := pair cell839 cell840
end GoldbachEnergy
