import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_40
import TotientGrid_L3_77
import TotientGrid_L3_78
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell1115 : Covered 1115 1116 := singleton (i := 1115) (by rw [show 2*1115 = 2230 by decide, phi2230]; decide +kernel)
theorem phi2236 : Nat.totient 2236 = 1008 := step (p := 2) (m := 1118) (by decide +kernel) (by decide) phi1118 (by decide +kernel)
theorem cell1119 : Covered 1119 1120 := singleton (i := 1119) (by rw [show 2*1119 = 2238 by decide, phi2238]; decide +kernel)
theorem cell1121 : Covered 1121 1122 := singleton (i := 1121) (by rw [show 2*1121 = 2242 by decide, phi2242]; decide +kernel)
theorem phi2248 : Nat.totient 2248 = 1120 := step (p := 2) (m := 1124) (by decide +kernel) (by decide) phi1124 (by decide +kernel)
theorem cell1126 : Covered 1126 1127 := singleton (i := 1126) (by rw [show 2*1126 = 2252 by decide, phi2252]; decide +kernel)
theorem phi2254 : Nat.totient 2254 = 924 := step (p := 2) (m := 1127) (by decide +kernel) (by decide) phi1127 (by decide +kernel)
theorem phi2260 : Nat.totient 2260 = 896 := step (p := 2) (m := 1130) (by decide +kernel) (by decide) phi1130 (by decide +kernel)
end GoldbachEnergy
