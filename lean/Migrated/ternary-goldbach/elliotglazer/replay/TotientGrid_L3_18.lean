import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_12
import TotientGrid_L2_13
import TotientGrid_L2_2
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi474 : Nat.totient 474 = 156 := step (p := 2) (m := 237) (by decide +kernel) (by decide) phi237 (by decide +kernel)
theorem cell239 : Covered 239 240 := singleton (i := 239) (by rw [show 2*239 = 478 by decide, phi478]; decide +kernel)
theorem cell241 : Covered 241 242 := singleton (i := 241) (by rw [show 2*241 = 482 by decide, phi482]; decide +kernel)
theorem phi245 : Nat.totient 245 = 168 := step (p := 5) (m := 49) (by decide +kernel) (by decide) phi49 (by decide +kernel)
theorem phi494 : Nat.totient 494 = 216 := step (p := 2) (m := 247) (by decide +kernel) (by decide) phi247 (by decide +kernel)
theorem phi498 : Nat.totient 498 = 164 := step (p := 2) (m := 249) (by decide +kernel) (by decide) phi249 (by decide +kernel)
theorem cell251 : Covered 251 252 := singleton (i := 251) (by rw [show 2*251 = 502 by decide, phi502]; decide +kernel)
theorem phi506 : Nat.totient 506 = 220 := step (p := 2) (m := 253) (by decide +kernel) (by decide) phi253 (by decide +kernel)
end GoldbachEnergy
