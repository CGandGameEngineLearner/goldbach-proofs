import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_10
import TotientGrid_L3_11
import TotientGrid_L3_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell141 : Covered 141 142 := singleton (i := 141) (by rw [show 2*141 = 282 by decide, phi282]; decide +kernel)
theorem cell142 : Covered 142 143 := singleton (i := 142) (by rw [show 2*142 = 284 by decide, phi284]; decide +kernel)
theorem cell143 : Covered 143 144 := singleton (i := 143) (by rw [show 2*143 = 286 by decide, phi286]; decide +kernel)
theorem cell145 : Covered 145 146 := singleton (i := 145) (by rw [show 2*145 = 290 by decide, phi290]; decide +kernel)
theorem cell146 : Covered 146 147 := singleton (i := 146) (by rw [show 2*146 = 292 by decide, phi292]; decide +kernel)
theorem phi294 : Nat.totient 294 = 84 := step (p := 2) (m := 147) (by decide +kernel) (by decide) phi147 (by decide +kernel)
theorem phi296 : Nat.totient 296 = 144 := step (p := 2) (m := 148) (by decide +kernel) (by decide) phi148 (by decide +kernel)
theorem phi306 : Nat.totient 306 = 96 := step (p := 2) (m := 153) (by decide +kernel) (by decide) phi153 (by decide +kernel)
end GoldbachEnergy
