import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_80
import TotientGrid_L4_83
import TotientGrid_L7_40
import TotientGrid_L7_41
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1147x1151 : Covered 1147 1151 := pair grid1147x1149 grid1149x1151
theorem grid1153x1156 : Covered 1153 1156 := pair cell1153 grid1154x1156
theorem grid1159x1161 : Covered 1159 1161 := pair cell1159 cell1160
theorem grid1163x1166 : Covered 1163 1166 := pair cell1163 grid1164x1166
end GoldbachEnergy
