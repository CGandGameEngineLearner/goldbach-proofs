import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_16
import TotientGrid_L2_17
import TotientGrid_L2_3
import TotientGrid_L2_6
import TotientGrid_L2_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi325 : Nat.totient 325 = 240 := step (p := 5) (m := 65) (by decide +kernel) (by decide) phi65 (by decide +kernel)
theorem phi652 : Nat.totient 652 = 324 := step (p := 2) (m := 326) (by decide +kernel) (by decide) phi326 (by decide +kernel)
theorem phi654 : Nat.totient 654 = 216 := step (p := 2) (m := 327) (by decide +kernel) (by decide) phi327 (by decide +kernel)
theorem phi658 : Nat.totient 658 = 276 := step (p := 2) (m := 329) (by decide +kernel) (by decide) phi329 (by decide +kernel)
theorem cell331 : Covered 331 332 := singleton (i := 331) (by rw [show 2*331 = 662 by decide, phi662]; decide +kernel)
theorem phi333 : Nat.totient 333 = 216 := step (p := 3) (m := 111) (by decide +kernel) (by decide) phi111 (by decide +kernel)
theorem phi668 : Nat.totient 668 = 332 := step (p := 2) (m := 334) (by decide +kernel) (by decide) phi334 (by decide +kernel)
theorem phi670 : Nat.totient 670 = 264 := step (p := 2) (m := 335) (by decide +kernel) (by decide) phi335 (by decide +kernel)
end GoldbachEnergy
