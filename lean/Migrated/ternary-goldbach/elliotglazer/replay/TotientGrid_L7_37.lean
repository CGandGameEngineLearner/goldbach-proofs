import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_74
import TotientGrid_L4_75
import TotientGrid_L4_76
import TotientGrid_L6_49
import TotientGrid_L6_50
import TotientGrid_L6_51
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1047x1049 : Covered 1047 1049 := pair cell1047 cell1048
theorem cell1050 : Covered 1050 1051 := singleton (i := 1050) (by rw [show 2*1050 = 2100 by decide, phi2100]; decide +kernel)
theorem cell1053 : Covered 1053 1054 := singleton (i := 1053) (by rw [show 2*1053 = 2106 by decide, phi2106]; decide +kernel)
theorem grid1060x1062 : Covered 1060 1062 := pair cell1060 cell1061
theorem cell1064 : Covered 1064 1065 := singleton (i := 1064) (by rw [show 2*1064 = 2128 by decide, phi2128]; decide +kernel)
theorem grid1067x1069 : Covered 1067 1069 := pair cell1067 cell1068
theorem cell1072 : Covered 1072 1073 := singleton (i := 1072) (by rw [show 2*1072 = 2144 by decide, phi2144]; decide +kernel)
theorem grid1074x1078 : Covered 1074 1078 := pair grid1074x1076 grid1076x1078
end GoldbachEnergy
