import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_25
import TotientGrid_L4_12
import TotientGrid_L4_24
import TotientGrid_L4_25
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell333 : Covered 333 334 := singleton (i := 333) (by rw [show 2*333 = 666 by decide, phi666]; decide +kernel)
theorem cell338 : Covered 338 339 := singleton (i := 338) (by rw [show 2*338 = 676 by decide, phi676]; decide +kernel)
theorem phi680 : Nat.totient 680 = 256 := step (p := 2) (m := 340) (by decide +kernel) (by decide) phi340 (by decide +kernel)
theorem phi684 : Nat.totient 684 = 216 := step (p := 2) (m := 342) (by decide +kernel) (by decide) phi342 (by decide +kernel)
theorem cell343 : Covered 343 344 := singleton (i := 343) (by rw [show 2*343 = 686 by decide, phi686]; decide +kernel)
theorem phi688 : Nat.totient 688 = 336 := step (p := 2) (m := 344) (by decide +kernel) (by decide) phi344 (by decide +kernel)
theorem cell345 : Covered 345 346 := singleton (i := 345) (by rw [show 2*345 = 690 by decide, phi690]; decide +kernel)
theorem grid346x348 : Covered 346 348 := pair cell346 cell347
end GoldbachEnergy
