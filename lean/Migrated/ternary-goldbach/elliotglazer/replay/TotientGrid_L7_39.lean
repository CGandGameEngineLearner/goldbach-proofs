import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_76
import TotientGrid_L3_77
import TotientGrid_L4_79
import TotientGrid_L6_53
import TotientGrid_L6_54
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1109x1111 : Covered 1109 1111 := pair cell1109 cell1110
theorem grid1111x1113 : Covered 1111 1113 := pair cell1111 cell1112
theorem cell1116 : Covered 1116 1117 := singleton (i := 1116) (by rw [show 2*1116 = 2232 by decide, phi2232]; decide +kernel)
theorem grid1117x1120 : Covered 1117 1120 := pair cell1117 grid1118x1120
theorem grid1122x1124 : Covered 1122 1124 := pair cell1122 cell1123
theorem cell1125 : Covered 1125 1126 := singleton (i := 1125) (by rw [show 2*1125 = 2250 by decide, phi2250]; decide +kernel)
theorem cell1128 : Covered 1128 1129 := singleton (i := 1128) (by rw [show 2*1128 = 2256 by decide, phi2256]; decide +kernel)
theorem grid1129x1133 : Covered 1129 1133 := pair grid1129x1131 grid1131x1133
end GoldbachEnergy
