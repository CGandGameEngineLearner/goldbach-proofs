import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_27
import TotientGrid_L4_40
import TotientGrid_L4_80
import TotientGrid_L4_81
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell1118 : Covered 1118 1119 := singleton (i := 1118) (by rw [show 2*1118 = 2236 by decide, phi2236]; decide +kernel)
theorem phi2244 : Nat.totient 2244 = 640 := step (p := 2) (m := 1122) (by decide +kernel) (by decide) phi1122 (by decide +kernel)
theorem cell1124 : Covered 1124 1125 := singleton (i := 1124) (by rw [show 2*1124 = 2248 by decide, phi2248]; decide +kernel)
theorem phi1125 : Nat.totient 1125 = 600 := step (p := 3) (m := 375) (by decide +kernel) (by decide) phi375 (by decide +kernel)
theorem cell1127 : Covered 1127 1128 := singleton (i := 1127) (by rw [show 2*1127 = 2254 by decide, phi2254]; decide +kernel)
theorem cell1130 : Covered 1130 1131 := singleton (i := 1130) (by rw [show 2*1130 = 2260 by decide, phi2260]; decide +kernel)
theorem cell1131 : Covered 1131 1132 := singleton (i := 1131) (by rw [show 2*1131 = 2262 by decide, phi2262]; decide +kernel)
theorem cell1132 : Covered 1132 1133 := singleton (i := 1132) (by rw [show 2*1132 = 2264 by decide, phi2264]; decide +kernel)
end GoldbachEnergy
