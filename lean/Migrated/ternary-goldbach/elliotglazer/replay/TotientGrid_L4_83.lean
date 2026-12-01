import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_28
import TotientGrid_L3_41
import TotientGrid_L3_80
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell1157 : Covered 1157 1158 := singleton (i := 1157) (by rw [show 2*1157 = 2314 by decide, phi2314]; decide +kernel)
theorem phi2316 : Nat.totient 2316 = 768 := step (p := 2) (m := 1158) (by decide +kernel) (by decide) phi1158 (by decide +kernel)
theorem cell1159 : Covered 1159 1160 := singleton (i := 1159) (by rw [show 2*1159 = 2318 by decide, phi2318]; decide +kernel)
theorem phi1161 : Nat.totient 1161 = 756 := step (p := 3) (m := 387) (by decide +kernel) (by decide) phi387 (by decide +kernel)
theorem phi2324 : Nat.totient 2324 = 984 := step (p := 2) (m := 1162) (by decide +kernel) (by decide) phi1162 (by decide +kernel)
theorem cell1165 : Covered 1165 1166 := singleton (i := 1165) (by rw [show 2*1165 = 2330 by decide, phi2330]; decide +kernel)
end GoldbachEnergy
