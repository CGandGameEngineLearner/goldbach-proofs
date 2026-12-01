import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_72
import TotientGrid_L5_56
import TotientGrid_L5_57
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell996 : Covered 996 997 := singleton (i := 996) (by rw [show 2*996 = 1992 by decide, phi1992]; decide +kernel)
theorem cell999 : Covered 999 1000 := singleton (i := 999) (by rw [show 2*999 = 1998 by decide, phi1998]; decide +kernel)
theorem grid1001x1003 : Covered 1001 1003 := pair cell1001 cell1002
theorem grid1003x1005 : Covered 1003 1005 := pair cell1003 cell1004
theorem grid1005x1007 : Covered 1005 1007 := pair cell1005 cell1006
theorem grid1010x1012 : Covered 1010 1012 := pair cell1010 cell1011
theorem cell1012 : Covered 1012 1013 := singleton (i := 1012) (by rw [show 2*1012 = 2024 by decide, phi2024]; decide +kernel)
theorem cell1014 : Covered 1014 1015 := singleton (i := 1014) (by rw [show 2*1014 = 2028 by decide, phi2028]; decide +kernel)
end GoldbachEnergy
