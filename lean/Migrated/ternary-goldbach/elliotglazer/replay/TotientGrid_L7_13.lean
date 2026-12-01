import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_28
import TotientGrid_L3_29
import TotientGrid_L4_27
import TotientGrid_L6_17
import TotientGrid_L6_18
import TotientGrid_L6_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid380x382 : Covered 380 382 := pair cell380 cell381
theorem grid389x391 : Covered 389 391 := pair cell389 cell390
theorem cell392 : Covered 392 393 := singleton (i := 392) (by rw [show 2*392 = 784 by decide, phi784]; decide +kernel)
theorem cell396 : Covered 396 397 := singleton (i := 396) (by rw [show 2*396 = 792 by decide, phi792]; decide +kernel)
theorem grid397x400 : Covered 397 400 := pair cell397 grid398x400
theorem phi800 : Nat.totient 800 = 320 := step (p := 2) (m := 400) (by decide +kernel) (by decide) phi400 (by decide +kernel)
theorem cell405 : Covered 405 406 := singleton (i := 405) (by rw [show 2*405 = 810 by decide, phi810]; decide +kernel)
theorem cell408 : Covered 408 409 := singleton (i := 408) (by rw [show 2*408 = 816 by decide, phi816]; decide +kernel)
end GoldbachEnergy
