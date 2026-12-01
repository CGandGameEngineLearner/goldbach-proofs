import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_80
import TotientGrid_L6_52
import TotientGrid_L7_38
import TotientGrid_L8_29
import TotientGrid_L8_30
import TotientGrid_L9_21
import TotientGrid_L9_22
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1088x1090 : Covered 1088 1090 := pair cell1088 cell1089
theorem grid1097x1102 : Covered 1097 1102 := pair grid1097x1099 grid1099x1102
theorem grid1102x1106 : Covered 1102 1106 := pair grid1102x1104 grid1104x1106
theorem grid1111x1120 : Covered 1111 1120 := pair grid1111x1115 grid1115x1120
theorem grid1120x1122 : Covered 1120 1122 := pair cell1120 cell1121
theorem grid1124x1129 : Covered 1124 1129 := pair grid1124x1126 grid1126x1129
theorem grid1133x1138 : Covered 1133 1138 := pair grid1133x1135 grid1135x1138
theorem grid1138x1147 : Covered 1138 1147 := pair grid1138x1142 grid1142x1147
end GoldbachEnergy
