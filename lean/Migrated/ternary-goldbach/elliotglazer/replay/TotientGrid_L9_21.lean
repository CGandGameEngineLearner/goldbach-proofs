import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_78
import TotientGrid_L4_80
import TotientGrid_L5_62
import TotientGrid_L5_63
import TotientGrid_L7_38
import TotientGrid_L7_39
import TotientGrid_L8_29
import TotientGrid_L8_30
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell1088 : Covered 1088 1089 := singleton (i := 1088) (by rw [show 2*1088 = 2176 by decide, phi2176]; decide +kernel)
theorem grid1090x1093 : Covered 1090 1093 := pair cell1090 grid1091x1093
theorem grid1099x1102 : Covered 1099 1102 := pair cell1099 grid1100x1102
theorem grid1104x1106 : Covered 1104 1106 := pair cell1104 cell1105
theorem grid1106x1111 : Covered 1106 1111 := pair grid1106x1108 grid1108x1111
theorem grid1115x1120 : Covered 1115 1120 := pair grid1115x1117 grid1117x1120
theorem cell1120 : Covered 1120 1121 := singleton (i := 1120) (by rw [show 2*1120 = 2240 by decide, phi2240]; decide +kernel)
theorem grid1126x1129 : Covered 1126 1129 := pair cell1126 grid1127x1129
end GoldbachEnergy
