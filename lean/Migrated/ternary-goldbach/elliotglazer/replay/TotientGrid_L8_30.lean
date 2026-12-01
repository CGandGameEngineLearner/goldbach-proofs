import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_80
import TotientGrid_L4_81
import TotientGrid_L5_64
import TotientGrid_L6_54
import TotientGrid_L7_19
import TotientGrid_L7_39
import TotientGrid_L7_40
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1115x1117 : Covered 1115 1117 := pair cell1115 cell1116
theorem phi2240 : Nat.totient 2240 = 768 := step (p := 2) (m := 1120) (by decide +kernel) (by decide) phi1120 (by decide +kernel)
theorem grid1124x1126 : Covered 1124 1126 := pair cell1124 cell1125
theorem grid1127x1129 : Covered 1127 1129 := pair cell1127 cell1128
theorem cell1134 : Covered 1134 1135 := singleton (i := 1134) (by rw [show 2*1134 = 2268 by decide, phi2268]; decide +kernel)
theorem grid1136x1138 : Covered 1136 1138 := pair cell1136 cell1137
theorem grid1140x1142 : Covered 1140 1142 := pair cell1140 cell1141
theorem grid1144x1147 : Covered 1144 1147 := pair cell1144 grid1145x1147
end GoldbachEnergy
