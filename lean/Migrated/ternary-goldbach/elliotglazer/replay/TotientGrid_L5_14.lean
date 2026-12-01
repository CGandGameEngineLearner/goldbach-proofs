import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_17
import TotientGrid_L4_18
import TotientGrid_L4_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell244 : Covered 244 245 := singleton (i := 244) (by rw [show 2*244 = 488 by decide, phi488]; decide +kernel)
theorem cell245 : Covered 245 246 := singleton (i := 245) (by rw [show 2*245 = 490 by decide, phi490]; decide +kernel)
theorem cell246 : Covered 246 247 := singleton (i := 246) (by rw [show 2*246 = 492 by decide, phi492]; decide +kernel)
theorem phi496 : Nat.totient 496 = 240 := step (p := 2) (m := 248) (by decide +kernel) (by decide) phi248 (by decide +kernel)
theorem phi500 : Nat.totient 500 = 200 := step (p := 2) (m := 250) (by decide +kernel) (by decide) phi250 (by decide +kernel)
theorem grid253x255 : Covered 253 255 := pair cell253 cell254
theorem cell255 : Covered 255 256 := singleton (i := 255) (by rw [show 2*255 = 510 by decide, phi510]; decide +kernel)
theorem cell258 : Covered 258 259 := singleton (i := 258) (by rw [show 2*258 = 516 by decide, phi516]; decide +kernel)
end GoldbachEnergy
