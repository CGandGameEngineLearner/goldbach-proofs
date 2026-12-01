import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_27
import TotientGrid_L3_39
import TotientGrid_L3_40
import TotientGrid_L3_76
import TotientGrid_L3_77
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2204 : Nat.totient 2204 = 1008 := step (p := 2) (m := 1102) (by decide +kernel) (by decide) phi1102 (by decide +kernel)
theorem phi2210 : Nat.totient 2210 = 768 := step (p := 2) (m := 1105) (by decide +kernel) (by decide) phi1105 (by decide +kernel)
theorem phi2212 : Nat.totient 2212 = 936 := step (p := 2) (m := 1106) (by decide +kernel) (by decide) phi1106 (by decide +kernel)
theorem phi1107 : Nat.totient 1107 = 720 := step (p := 3) (m := 369) (by decide +kernel) (by decide) phi369 (by decide +kernel)
theorem phi2216 : Nat.totient 2216 = 1104 := step (p := 2) (m := 1108) (by decide +kernel) (by decide) phi1108 (by decide +kernel)
theorem cell1111 : Covered 1111 1112 := singleton (i := 1111) (by rw [show 2*1111 = 2222 by decide, phi2222]; decide +kernel)
theorem phi2226 : Nat.totient 2226 = 624 := step (p := 2) (m := 1113) (by decide +kernel) (by decide) phi1113 (by decide +kernel)
theorem cell1114 : Covered 1114 1115 := singleton (i := 1114) (by rw [show 2*1114 = 2228 by decide, phi2228]; decide +kernel)
end GoldbachEnergy
