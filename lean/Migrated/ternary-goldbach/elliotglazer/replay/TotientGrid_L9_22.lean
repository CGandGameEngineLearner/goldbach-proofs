import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_81
import TotientGrid_L5_65
import TotientGrid_L6_54
import TotientGrid_L7_41
import TotientGrid_L8_30
import TotientGrid_L8_31
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1133x1135 : Covered 1133 1135 := pair cell1133 cell1134
theorem grid1135x1138 : Covered 1135 1138 := pair cell1135 grid1136x1138
theorem grid1138x1142 : Covered 1138 1142 := pair grid1138x1140 grid1140x1142
theorem grid1142x1147 : Covered 1142 1147 := pair grid1142x1144 grid1144x1147
theorem grid1158x1161 : Covered 1158 1161 := pair cell1158 grid1159x1161
theorem grid1161x1166 : Covered 1161 1166 := pair grid1161x1163 grid1163x1166
end GoldbachEnergy
