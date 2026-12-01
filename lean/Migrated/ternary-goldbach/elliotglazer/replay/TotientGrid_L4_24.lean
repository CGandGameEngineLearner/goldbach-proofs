import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_13
import TotientGrid_L3_24
import TotientGrid_L3_25
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi666 : Nat.totient 666 = 216 := step (p := 2) (m := 333) (by decide +kernel) (by decide) phi333 (by decide +kernel)
theorem cell334 : Covered 334 335 := singleton (i := 334) (by rw [show 2*334 = 668 by decide, phi668]; decide +kernel)
theorem cell335 : Covered 335 336 := singleton (i := 335) (by rw [show 2*335 = 670 by decide, phi670]; decide +kernel)
theorem phi676 : Nat.totient 676 = 312 := step (p := 2) (m := 338) (by decide +kernel) (by decide) phi338 (by decide +kernel)
theorem cell339 : Covered 339 340 := singleton (i := 339) (by rw [show 2*339 = 678 by decide, phi678]; decide +kernel)
theorem cell341 : Covered 341 342 := singleton (i := 341) (by rw [show 2*341 = 682 by decide, phi682]; decide +kernel)
theorem phi686 : Nat.totient 686 = 294 := step (p := 2) (m := 343) (by decide +kernel) (by decide) phi343 (by decide +kernel)
theorem phi690 : Nat.totient 690 = 176 := step (p := 2) (m := 345) (by decide +kernel) (by decide) phi345 (by decide +kernel)
end GoldbachEnergy
