import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_70
import TotientGrid_L4_69
import TotientGrid_L4_71
import TotientGrid_L6_46
import TotientGrid_L7_35
import TotientGrid_L8_25
import TotientGrid_L9_18
import TotientGrid_L9_19
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid947x956 : Covered 947 956 := pair grid947x951 grid951x956
theorem cell960 : Covered 960 961 := singleton (i := 960) (by rw [show 2*960 = 1920 by decide, phi1920]; decide +kernel)
theorem grid972x974 : Covered 972 974 := pair cell972 cell973
theorem grid974x983 : Covered 974 983 := pair grid974x978 grid978x983
theorem grid987x992 : Covered 987 992 := pair grid987x989 grid989x992
theorem grid992x996 : Covered 992 996 := pair grid992x994 grid994x996
theorem grid998x1001 : Covered 998 1001 := pair cell998 grid999x1001
theorem grid1008x1010 : Covered 1008 1010 := pair cell1008 cell1009
end GoldbachEnergy
