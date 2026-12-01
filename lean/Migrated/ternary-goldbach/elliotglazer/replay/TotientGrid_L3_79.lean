import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_19
import TotientGrid_L2_27
import TotientGrid_L2_52
import TotientGrid_L2_53
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2278 : Nat.totient 2278 = 1056 := step (p := 2) (m := 1139) (by decide +kernel) (by decide) phi1139 (by decide +kernel)
theorem phi2282 : Nat.totient 2282 = 972 := step (p := 2) (m := 1141) (by decide +kernel) (by decide) phi1141 (by decide +kernel)
theorem phi2284 : Nat.totient 2284 = 1140 := step (p := 2) (m := 1142) (by decide +kernel) (by decide) phi1142 (by decide +kernel)
theorem phi1143 : Nat.totient 1143 = 756 := step (p := 3) (m := 381) (by decide +kernel) (by decide) phi381 (by decide +kernel)
theorem phi2290 : Nat.totient 2290 = 912 := step (p := 2) (m := 1145) (by decide +kernel) (by decide) phi1145 (by decide +kernel)
theorem phi2294 : Nat.totient 2294 = 1080 := step (p := 2) (m := 1147) (by decide +kernel) (by decide) phi1147 (by decide +kernel)
theorem phi2298 : Nat.totient 2298 = 764 := step (p := 2) (m := 1149) (by decide +kernel) (by decide) phi1149 (by decide +kernel)
theorem cell1151 : Covered 1151 1152 := singleton (i := 1151) (by rw [show 2*1151 = 2302 by decide, phi2302]; decide +kernel)
end GoldbachEnergy
