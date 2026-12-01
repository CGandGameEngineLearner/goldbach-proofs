import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_14
import TotientGrid_L3_27
import TotientGrid_L3_28
import TotientGrid_L3_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi375 : Nat.totient 375 = 200 := step (p := 3) (m := 125) (by decide +kernel) (by decide) phi125 (by decide +kernel)
theorem cell377 : Covered 377 378 := singleton (i := 377) (by rw [show 2*377 = 754 by decide, phi754]; decide +kernel)
theorem cell381 : Covered 381 382 := singleton (i := 381) (by rw [show 2*381 = 762 by decide, phi762]; decide +kernel)
theorem cell382 : Covered 382 383 := singleton (i := 382) (by rw [show 2*382 = 764 by decide, phi764]; decide +kernel)
theorem phi770 : Nat.totient 770 = 240 := step (p := 2) (m := 385) (by decide +kernel) (by decide) phi385 (by decide +kernel)
theorem cell386 : Covered 386 387 := singleton (i := 386) (by rw [show 2*386 = 772 by decide, phi772]; decide +kernel)
theorem phi774 : Nat.totient 774 = 252 := step (p := 2) (m := 387) (by decide +kernel) (by decide) phi387 (by decide +kernel)
theorem phi776 : Nat.totient 776 = 384 := step (p := 2) (m := 388) (by decide +kernel) (by decide) phi388 (by decide +kernel)
end GoldbachEnergy
