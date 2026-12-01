import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_18
import TotientGrid_L2_27
import TotientGrid_L2_51
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2222 : Nat.totient 2222 = 1000 := step (p := 2) (m := 1111) (by decide +kernel) (by decide) phi1111 (by decide +kernel)
theorem phi1113 : Nat.totient 1113 = 624 := step (p := 3) (m := 371) (by decide +kernel) (by decide) phi371 (by decide +kernel)
theorem phi2228 : Nat.totient 2228 = 1112 := step (p := 2) (m := 1114) (by decide +kernel) (by decide) phi1114 (by decide +kernel)
theorem phi2230 : Nat.totient 2230 = 888 := step (p := 2) (m := 1115) (by decide +kernel) (by decide) phi1115 (by decide +kernel)
theorem cell1117 : Covered 1117 1118 := singleton (i := 1117) (by rw [show 2*1117 = 2234 by decide, phi2234]; decide +kernel)
theorem phi2238 : Nat.totient 2238 = 744 := step (p := 2) (m := 1119) (by decide +kernel) (by decide) phi1119 (by decide +kernel)
theorem phi2242 : Nat.totient 2242 = 1044 := step (p := 2) (m := 1121) (by decide +kernel) (by decide) phi1121 (by decide +kernel)
theorem cell1123 : Covered 1123 1124 := singleton (i := 1123) (by rw [show 2*1123 = 2246 by decide, phi2246]; decide +kernel)
end GoldbachEnergy
