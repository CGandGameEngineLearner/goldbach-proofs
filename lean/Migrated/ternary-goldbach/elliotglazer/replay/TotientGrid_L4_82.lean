import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_28
import TotientGrid_L3_41
import TotientGrid_L3_79
import TotientGrid_L3_80
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell1142 : Covered 1142 1143 := singleton (i := 1142) (by rw [show 2*1142 = 2284 by decide, phi2284]; decide +kernel)
theorem phi2286 : Nat.totient 2286 = 756 := step (p := 2) (m := 1143) (by decide +kernel) (by decide) phi1143 (by decide +kernel)
theorem cell1145 : Covered 1145 1146 := singleton (i := 1145) (by rw [show 2*1145 = 2290 by decide, phi2290]; decide +kernel)
theorem phi2292 : Nat.totient 2292 = 760 := step (p := 2) (m := 1146) (by decide +kernel) (by decide) phi1146 (by decide +kernel)
theorem cell1147 : Covered 1147 1148 := singleton (i := 1147) (by rw [show 2*1147 = 2294 by decide, phi2294]; decide +kernel)
theorem cell1149 : Covered 1149 1150 := singleton (i := 1149) (by rw [show 2*1149 = 2298 by decide, phi2298]; decide +kernel)
theorem cell1154 : Covered 1154 1155 := singleton (i := 1154) (by rw [show 2*1154 = 2308 by decide, phi2308]; decide +kernel)
theorem phi1155 : Nat.totient 1155 = 480 := step (p := 3) (m := 385) (by decide +kernel) (by decide) phi385 (by decide +kernel)
end GoldbachEnergy
