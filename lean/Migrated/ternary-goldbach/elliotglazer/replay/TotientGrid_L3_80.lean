import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_28
import TotientGrid_L2_53
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell1153 : Covered 1153 1154 := singleton (i := 1153) (by rw [show 2*1153 = 2306 by decide, phi2306]; decide +kernel)
theorem phi2308 : Nat.totient 2308 = 1152 := step (p := 2) (m := 1154) (by decide +kernel) (by decide) phi1154 (by decide +kernel)
theorem phi2314 : Nat.totient 2314 = 1056 := step (p := 2) (m := 1157) (by decide +kernel) (by decide) phi1157 (by decide +kernel)
theorem phi2318 : Nat.totient 2318 = 1080 := step (p := 2) (m := 1159) (by decide +kernel) (by decide) phi1159 (by decide +kernel)
theorem cell1163 : Covered 1163 1164 := singleton (i := 1163) (by rw [show 2*1163 = 2326 by decide, phi2326]; decide +kernel)
theorem phi2330 : Nat.totient 2330 = 928 := step (p := 2) (m := 1165) (by decide +kernel) (by decide) phi1165 (by decide +kernel)
end GoldbachEnergy
