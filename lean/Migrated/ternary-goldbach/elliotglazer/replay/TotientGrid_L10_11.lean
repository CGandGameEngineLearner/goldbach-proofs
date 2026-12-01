import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L5_47
import TotientGrid_L5_50
import TotientGrid_L6_38
import TotientGrid_L7_28
import TotientGrid_L7_29
import TotientGrid_L8_22
import TotientGrid_L8_24
import TotientGrid_L9_15
import TotientGrid_L9_16
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid810x814 : Covered 810 814 := pair grid810x812 grid812x814
theorem grid814x819 : Covered 814 819 := pair grid814x816 grid816x819
theorem grid832x834 : Covered 832 834 := pair cell832 cell833
theorem grid837x841 : Covered 837 841 := pair grid837x839 grid839x841
theorem grid846x855 : Covered 846 855 := pair grid846x850 grid850x855
theorem cell864 : Covered 864 865 := singleton (i := 864) (by rw [show 2*864 = 1728 by decide, phi1728]; decide +kernel)
theorem grid878x883 : Covered 878 883 := pair grid878x880 grid880x883
theorem grid887x892 : Covered 887 892 := pair grid887x889 grid889x892
end GoldbachEnergy
