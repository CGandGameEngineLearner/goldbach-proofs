import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_28
import TotientGrid_L4_14
import TotientGrid_L4_27
import TotientGrid_L4_28
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid382x384 : Covered 382 384 := pair cell382 cell383
theorem cell385 : Covered 385 386 := singleton (i := 385) (by rw [show 2*385 = 770 by decide, phi770]; decide +kernel)
theorem cell387 : Covered 387 388 := singleton (i := 387) (by rw [show 2*387 = 774 by decide, phi774]; decide +kernel)
theorem cell388 : Covered 388 389 := singleton (i := 388) (by rw [show 2*388 = 776 by decide, phi776]; decide +kernel)
theorem phi780 : Nat.totient 780 = 192 := step (p := 2) (m := 390) (by decide +kernel) (by decide) phi390 (by decide +kernel)
theorem grid393x395 : Covered 393 395 := pair cell393 cell394
theorem cell399 : Covered 399 400 := singleton (i := 399) (by rw [show 2*399 = 798 by decide, phi798]; decide +kernel)
theorem cell402 : Covered 402 403 := singleton (i := 402) (by rw [show 2*402 = 804 by decide, phi804]; decide +kernel)
end GoldbachEnergy
