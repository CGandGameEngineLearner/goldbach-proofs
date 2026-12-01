import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_29
import TotientGrid_L5_24
import TotientGrid_L6_18
import TotientGrid_L6_19
import TotientGrid_L6_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid409x413 : Covered 409 413 := pair grid409x411 grid411x413
theorem grid413x415 : Covered 413 415 := pair cell413 cell414
theorem phi832 : Nat.totient 832 = 384 := step (p := 2) (m := 416) (by decide +kernel) (by decide) phi416 (by decide +kernel)
theorem cell420 : Covered 420 421 := singleton (i := 420) (by rw [show 2*420 = 840 by decide, phi840]; decide +kernel)
theorem grid424x427 : Covered 424 427 := pair cell424 grid425x427
theorem grid429x432 : Covered 429 432 := pair cell429 grid430x432
theorem grid434x437 : Covered 434 437 := pair cell434 grid435x437
theorem cell440 : Covered 440 441 := singleton (i := 440) (by rw [show 2*440 = 880 by decide, phi880]; decide +kernel)
end GoldbachEnergy
