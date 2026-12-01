import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_40
import TotientGrid_L4_79
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell1102 : Covered 1102 1103 := singleton (i := 1102) (by rw [show 2*1102 = 2204 by decide, phi2204]; decide +kernel)
theorem cell1105 : Covered 1105 1106 := singleton (i := 1105) (by rw [show 2*1105 = 2210 by decide, phi2210]; decide +kernel)
theorem cell1106 : Covered 1106 1107 := singleton (i := 1106) (by rw [show 2*1106 = 2212 by decide, phi2212]; decide +kernel)
theorem phi2214 : Nat.totient 2214 = 720 := step (p := 2) (m := 1107) (by decide +kernel) (by decide) phi1107 (by decide +kernel)
theorem cell1108 : Covered 1108 1109 := singleton (i := 1108) (by rw [show 2*1108 = 2216 by decide, phi2216]; decide +kernel)
theorem phi2220 : Nat.totient 2220 = 576 := step (p := 2) (m := 1110) (by decide +kernel) (by decide) phi1110 (by decide +kernel)
theorem phi2224 : Nat.totient 2224 = 1104 := step (p := 2) (m := 1112) (by decide +kernel) (by decide) phi1112 (by decide +kernel)
theorem cell1113 : Covered 1113 1114 := singleton (i := 1113) (by rw [show 2*1113 = 2226 by decide, phi2226]; decide +kernel)
end GoldbachEnergy
