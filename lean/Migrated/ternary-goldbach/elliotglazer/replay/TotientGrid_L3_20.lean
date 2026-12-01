import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_13
import TotientGrid_L2_14
import TotientGrid_L2_3
import TotientGrid_L2_5
import TotientGrid_L2_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi534 : Nat.totient 534 = 176 := step (p := 2) (m := 267) (by decide +kernel) (by decide) phi267 (by decide +kernel)
theorem cell269 : Covered 269 270 := singleton (i := 269) (by rw [show 2*269 = 538 by decide, phi538]; decide +kernel)
theorem cell271 : Covered 271 272 := singleton (i := 271) (by rw [show 2*271 = 542 by decide, phi542]; decide +kernel)
theorem phi273 : Nat.totient 273 = 144 := step (p := 3) (m := 91) (by decide +kernel) (by decide) phi91 (by decide +kernel)
theorem phi548 : Nat.totient 548 = 272 := step (p := 2) (m := 274) (by decide +kernel) (by decide) phi274 (by decide +kernel)
theorem phi275 : Nat.totient 275 = 200 := step (p := 5) (m := 55) (by decide +kernel) (by decide) phi55 (by decide +kernel)
theorem cell277 : Covered 277 278 := singleton (i := 277) (by rw [show 2*277 = 554 by decide, phi554]; decide +kernel)
theorem phi556 : Nat.totient 556 = 276 := step (p := 2) (m := 278) (by decide +kernel) (by decide) phi278 (by decide +kernel)
end GoldbachEnergy
