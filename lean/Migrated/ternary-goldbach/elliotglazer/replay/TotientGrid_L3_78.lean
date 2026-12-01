import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_18
import TotientGrid_L2_27
import TotientGrid_L2_51
import TotientGrid_L2_52
import TotientGrid_L2_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2252 : Nat.totient 2252 = 1124 := step (p := 2) (m := 1126) (by decide +kernel) (by decide) phi1126 (by decide +kernel)
theorem phi1127 : Nat.totient 1127 = 924 := step (p := 7) (m := 161) (by decide +kernel) (by decide) phi161 (by decide +kernel)
theorem cell1129 : Covered 1129 1130 := singleton (i := 1129) (by rw [show 2*1129 = 2258 by decide, phi2258]; decide +kernel)
theorem phi1131 : Nat.totient 1131 = 672 := step (p := 3) (m := 377) (by decide +kernel) (by decide) phi377 (by decide +kernel)
theorem phi2266 : Nat.totient 2266 = 1020 := step (p := 2) (m := 1133) (by decide +kernel) (by decide) phi1133 (by decide +kernel)
theorem phi2270 : Nat.totient 2270 = 904 := step (p := 2) (m := 1135) (by decide +kernel) (by decide) phi1135 (by decide +kernel)
theorem phi2274 : Nat.totient 2274 = 756 := step (p := 2) (m := 1137) (by decide +kernel) (by decide) phi1137 (by decide +kernel)
theorem phi2276 : Nat.totient 2276 = 1136 := step (p := 2) (m := 1138) (by decide +kernel) (by decide) phi1138 (by decide +kernel)
end GoldbachEnergy
