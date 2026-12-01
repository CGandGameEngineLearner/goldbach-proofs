import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_26
import TotientGrid_L4_25
import TotientGrid_L5_19
import TotientGrid_L5_20
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell340 : Covered 340 341 := singleton (i := 340) (by rw [show 2*340 = 680 by decide, phi680]; decide +kernel)
theorem cell342 : Covered 342 343 := singleton (i := 342) (by rw [show 2*342 = 684 by decide, phi684]; decide +kernel)
theorem cell344 : Covered 344 345 := singleton (i := 344) (by rw [show 2*344 = 688 by decide, phi688]; decide +kernel)
theorem cell348 : Covered 348 349 := singleton (i := 348) (by rw [show 2*348 = 696 by decide, phi696]; decide +kernel)
theorem cell350 : Covered 350 351 := singleton (i := 350) (by rw [show 2*350 = 700 by decide, phi700]; decide +kernel)
theorem cell351 : Covered 351 352 := singleton (i := 351) (by rw [show 2*351 = 702 by decide, phi702]; decide +kernel)
theorem grid353x355 : Covered 353 355 := pair cell353 cell354
theorem grid355x357 : Covered 355 357 := pair cell355 cell356
end GoldbachEnergy
