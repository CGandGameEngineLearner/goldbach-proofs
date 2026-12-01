import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_17
import TotientGrid_L2_18
import TotientGrid_L2_6
import TotientGrid_L2_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell353 : Covered 353 354 := singleton (i := 353) (by rw [show 2*353 = 706 by decide, phi706]; decide +kernel)
theorem phi710 : Nat.totient 710 = 280 := step (p := 2) (m := 355) (by decide +kernel) (by decide) phi355 (by decide +kernel)
theorem phi357 : Nat.totient 357 = 192 := step (p := 3) (m := 119) (by decide +kernel) (by decide) phi119 (by decide +kernel)
theorem phi716 : Nat.totient 716 = 356 := step (p := 2) (m := 358) (by decide +kernel) (by decide) phi358 (by decide +kernel)
theorem cell359 : Covered 359 360 := singleton (i := 359) (by rw [show 2*359 = 718 by decide, phi718]; decide +kernel)
theorem phi722 : Nat.totient 722 = 342 := step (p := 2) (m := 361) (by decide +kernel) (by decide) phi361 (by decide +kernel)
theorem phi724 : Nat.totient 724 = 360 := step (p := 2) (m := 362) (by decide +kernel) (by decide) phi362 (by decide +kernel)
theorem phi363 : Nat.totient 363 = 220 := step (p := 3) (m := 121) (by decide +kernel) (by decide) phi121 (by decide +kernel)
end GoldbachEnergy
