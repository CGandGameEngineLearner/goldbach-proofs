import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_82
import TotientGrid_L4_83
import TotientGrid_L6_25
import TotientGrid_L6_54
import TotientGrid_L6_55
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2268 : Nat.totient 2268 = 648 := step (p := 2) (m := 1134) (by decide +kernel) (by decide) phi1134 (by decide +kernel)
theorem cell1136 : Covered 1136 1137 := singleton (i := 1136) (by rw [show 2*1136 = 2272 by decide, phi2272]; decide +kernel)
theorem cell1140 : Covered 1140 1141 := singleton (i := 1140) (by rw [show 2*1140 = 2280 by decide, phi2280]; decide +kernel)
theorem cell1144 : Covered 1144 1145 := singleton (i := 1144) (by rw [show 2*1144 = 2288 by decide, phi2288]; decide +kernel)
theorem grid1147x1149 : Covered 1147 1149 := pair cell1147 cell1148
theorem grid1149x1151 : Covered 1149 1151 := pair cell1149 cell1150
theorem grid1154x1156 : Covered 1154 1156 := pair cell1154 cell1155
theorem grid1156x1158 : Covered 1156 1158 := pair cell1156 cell1157
end GoldbachEnergy
