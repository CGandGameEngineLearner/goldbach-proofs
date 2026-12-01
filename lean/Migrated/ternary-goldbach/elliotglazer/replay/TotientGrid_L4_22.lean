import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_12
import TotientGrid_L3_22
import TotientGrid_L3_23
import TotientGrid_L3_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell305 : Covered 305 306 := singleton (i := 305) (by rw [show 2*305 = 610 by decide, phi610]; decide +kernel)
theorem cell309 : Covered 309 310 := singleton (i := 309) (by rw [show 2*309 = 618 by decide, phi618]; decide +kernel)
theorem phi620 : Nat.totient 620 = 240 := step (p := 2) (m := 310) (by decide +kernel) (by decide) phi310 (by decide +kernel)
theorem cell314 : Covered 314 315 := singleton (i := 314) (by rw [show 2*314 = 628 by decide, phi628]; decide +kernel)
theorem phi315 : Nat.totient 315 = 144 := step (p := 3) (m := 105) (by decide +kernel) (by decide) phi105 (by decide +kernel)
theorem phi632 : Nat.totient 632 = 312 := step (p := 2) (m := 316) (by decide +kernel) (by decide) phi316 (by decide +kernel)
theorem phi636 : Nat.totient 636 = 208 := step (p := 2) (m := 318) (by decide +kernel) (by decide) phi318 (by decide +kernel)
theorem cell319 : Covered 319 320 := singleton (i := 319) (by rw [show 2*319 = 638 by decide, phi638]; decide +kernel)
end GoldbachEnergy
