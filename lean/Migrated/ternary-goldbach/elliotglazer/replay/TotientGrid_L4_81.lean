import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_41
import TotientGrid_L3_78
import TotientGrid_L3_79
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2262 : Nat.totient 2262 = 672 := step (p := 2) (m := 1131) (by decide +kernel) (by decide) phi1131 (by decide +kernel)
theorem phi2264 : Nat.totient 2264 = 1128 := step (p := 2) (m := 1132) (by decide +kernel) (by decide) phi1132 (by decide +kernel)
theorem cell1133 : Covered 1133 1134 := singleton (i := 1133) (by rw [show 2*1133 = 2266 by decide, phi2266]; decide +kernel)
theorem cell1135 : Covered 1135 1136 := singleton (i := 1135) (by rw [show 2*1135 = 2270 by decide, phi2270]; decide +kernel)
theorem cell1137 : Covered 1137 1138 := singleton (i := 1137) (by rw [show 2*1137 = 2274 by decide, phi2274]; decide +kernel)
theorem cell1138 : Covered 1138 1139 := singleton (i := 1138) (by rw [show 2*1138 = 2276 by decide, phi2276]; decide +kernel)
theorem cell1139 : Covered 1139 1140 := singleton (i := 1139) (by rw [show 2*1139 = 2278 by decide, phi2278]; decide +kernel)
theorem cell1141 : Covered 1141 1142 := singleton (i := 1141) (by rw [show 2*1141 = 2282 by decide, phi2282]; decide +kernel)
end GoldbachEnergy
