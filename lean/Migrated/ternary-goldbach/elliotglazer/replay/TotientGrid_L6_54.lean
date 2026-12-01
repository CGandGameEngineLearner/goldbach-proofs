import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_78
import TotientGrid_L4_82
import TotientGrid_L5_32
import TotientGrid_L5_64
import TotientGrid_L5_65
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1129x1131 : Covered 1129 1131 := pair cell1129 cell1130
theorem grid1131x1133 : Covered 1131 1133 := pair cell1131 cell1132
theorem phi2272 : Nat.totient 2272 = 1120 := step (p := 2) (m := 1136) (by decide +kernel) (by decide) phi1136 (by decide +kernel)
theorem phi2280 : Nat.totient 2280 = 576 := step (p := 2) (m := 1140) (by decide +kernel) (by decide) phi1140 (by decide +kernel)
theorem grid1142x1144 : Covered 1142 1144 := pair cell1142 cell1143
theorem phi2288 : Nat.totient 2288 = 960 := step (p := 2) (m := 1144) (by decide +kernel) (by decide) phi1144 (by decide +kernel)
theorem grid1145x1147 : Covered 1145 1147 := pair cell1145 cell1146
theorem cell1148 : Covered 1148 1149 := singleton (i := 1148) (by rw [show 2*1148 = 2296 by decide, phi2296]; decide +kernel)
end GoldbachEnergy
