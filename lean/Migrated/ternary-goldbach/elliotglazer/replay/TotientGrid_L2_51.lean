import Totient
import TotientGrid_L0_0
import TotientGrid_L1_2
import TotientGrid_L1_23
import TotientGrid_L1_3
import TotientGrid_L1_6
import TotientGrid_L1_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2218 : Nat.totient 2218 = 1108 := step (p := 2) (m := 1109) (by decide +kernel) (by decide) phi1109 (by decide +kernel)
theorem phi1111 : Nat.totient 1111 = 1000 := step (p := 11) (m := 101) (by decide +kernel) (by decide) phi101 (by decide +kernel)
theorem phi1115 : Nat.totient 1115 = 888 := step (p := 5) (m := 223) (by decide +kernel) (by decide) phi223 (by decide +kernel)
theorem phi2234 : Nat.totient 2234 = 1116 := step (p := 2) (m := 1117) (by decide +kernel) (by decide) phi1117 (by decide +kernel)
theorem phi1119 : Nat.totient 1119 = 744 := step (p := 3) (m := 373) (by decide +kernel) (by decide) phi373 (by decide +kernel)
theorem phi1121 : Nat.totient 1121 = 1044 := step (p := 19) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem phi2246 : Nat.totient 2246 = 1122 := step (p := 2) (m := 1123) (by decide +kernel) (by decide) phi1123 (by decide +kernel)
theorem phi2258 : Nat.totient 2258 = 1128 := step (p := 2) (m := 1129) (by decide +kernel) (by decide) phi1129 (by decide +kernel)
end GoldbachEnergy
