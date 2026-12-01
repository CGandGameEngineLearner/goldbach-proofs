import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_69
import TotientGrid_L3_71
import TotientGrid_L5_56
import TotientGrid_L6_22
import TotientGrid_L6_46
import TotientGrid_L6_47
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell984 : Covered 984 985 := singleton (i := 984) (by rw [show 2*984 = 1968 by decide, phi1968]; decide +kernel)
theorem grid987x989 : Covered 987 989 := pair cell987 cell988
theorem cell990 : Covered 990 991 := singleton (i := 990) (by rw [show 2*990 = 1980 by decide, phi1980]; decide +kernel)
theorem phi1984 : Nat.totient 1984 = 960 := step (p := 2) (m := 992) (by decide +kernel) (by decide) phi992 (by decide +kernel)
theorem grid996x998 : Covered 996 998 := pair cell996 cell997
theorem phi2000 : Nat.totient 2000 = 800 := step (p := 2) (m := 1000) (by decide +kernel) (by decide) phi1000 (by decide +kernel)
theorem grid1001x1005 : Covered 1001 1005 := pair grid1001x1003 grid1003x1005
theorem grid1013x1015 : Covered 1013 1015 := pair cell1013 cell1014
end GoldbachEnergy
