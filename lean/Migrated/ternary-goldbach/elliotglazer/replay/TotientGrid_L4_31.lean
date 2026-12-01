import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_11
import TotientGrid_L3_16
import TotientGrid_L3_31
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi858 : Nat.totient 858 = 240 := step (p := 2) (m := 429) (by decide +kernel) (by decide) phi429 (by decide +kernel)
theorem phi860 : Nat.totient 860 = 336 := step (p := 2) (m := 430) (by decide +kernel) (by decide) phi430 (by decide +kernel)
theorem phi868 : Nat.totient 868 = 360 := step (p := 2) (m := 434) (by decide +kernel) (by decide) phi434 (by decide +kernel)
theorem phi870 : Nat.totient 870 = 224 := step (p := 2) (m := 435) (by decide +kernel) (by decide) phi435 (by decide +kernel)
theorem phi872 : Nat.totient 872 = 432 := step (p := 2) (m := 436) (by decide +kernel) (by decide) phi436 (by decide +kernel)
theorem cell437 : Covered 437 438 := singleton (i := 437) (by rw [show 2*437 = 874 by decide, phi874]; decide +kernel)
theorem phi876 : Nat.totient 876 = 288 := step (p := 2) (m := 438) (by decide +kernel) (by decide) phi438 (by decide +kernel)
theorem phi441 : Nat.totient 441 = 252 := step (p := 3) (m := 147) (by decide +kernel) (by decide) phi147 (by decide +kernel)
end GoldbachEnergy
