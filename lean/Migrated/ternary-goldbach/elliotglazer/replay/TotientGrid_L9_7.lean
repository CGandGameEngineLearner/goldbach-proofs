import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_29
import TotientGrid_L4_30
import TotientGrid_L5_22
import TotientGrid_L5_23
import TotientGrid_L6_17
import TotientGrid_L6_18
import TotientGrid_L7_13
import TotientGrid_L8_10
import TotientGrid_L8_11
import TotientGrid_L8_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid386x391 : Covered 386 391 := pair grid386x388 grid388x391
theorem grid391x395 : Covered 391 395 := pair grid391x393 grid393x395
theorem grid395x400 : Covered 395 400 := pair grid395x397 grid397x400
theorem grid400x402 : Covered 400 402 := pair cell400 cell401
theorem grid406x409 : Covered 406 409 := pair cell406 grid407x409
theorem grid416x418 : Covered 416 418 := pair cell416 cell417
theorem grid418x422 : Covered 418 422 := pair grid418x420 grid420x422
theorem cell432 : Covered 432 433 := singleton (i := 432) (by rw [show 2*432 = 864 by decide, phi864]; decide +kernel)
end GoldbachEnergy
