import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_18
import TotientGrid_L3_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell237 : Covered 237 238 := singleton (i := 237) (by rw [show 2*237 = 474 by decide, phi474]; decide +kernel)
theorem phi476 : Nat.totient 476 = 192 := step (p := 2) (m := 238) (by decide +kernel) (by decide) phi238 (by decide +kernel)
theorem phi484 : Nat.totient 484 = 220 := step (p := 2) (m := 242) (by decide +kernel) (by decide) phi242 (by decide +kernel)
theorem phi488 : Nat.totient 488 = 240 := step (p := 2) (m := 244) (by decide +kernel) (by decide) phi244 (by decide +kernel)
theorem phi490 : Nat.totient 490 = 168 := step (p := 2) (m := 245) (by decide +kernel) (by decide) phi245 (by decide +kernel)
theorem phi492 : Nat.totient 492 = 160 := step (p := 2) (m := 246) (by decide +kernel) (by decide) phi246 (by decide +kernel)
theorem cell247 : Covered 247 248 := singleton (i := 247) (by rw [show 2*247 = 494 by decide, phi494]; decide +kernel)
theorem cell249 : Covered 249 250 := singleton (i := 249) (by rw [show 2*249 = 498 by decide, phi498]; decide +kernel)
end GoldbachEnergy
