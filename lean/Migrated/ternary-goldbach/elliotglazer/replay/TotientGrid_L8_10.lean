import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_30
import TotientGrid_L4_28
import TotientGrid_L4_29
import TotientGrid_L5_23
import TotientGrid_L6_19
import TotientGrid_L7_13
import TotientGrid_L7_14
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid395x397 : Covered 395 397 := pair cell395 cell396
theorem cell400 : Covered 400 401 := singleton (i := 400) (by rw [show 2*400 = 800 by decide, phi800]; decide +kernel)
theorem grid404x406 : Covered 404 406 := pair cell404 cell405
theorem grid407x409 : Covered 407 409 := pair cell407 cell408
theorem cell416 : Covered 416 417 := singleton (i := 416) (by rw [show 2*416 = 832 by decide, phi832]; decide +kernel)
theorem grid420x422 : Covered 420 422 := pair cell420 cell421
theorem grid422x427 : Covered 422 427 := pair grid422x424 grid424x427
theorem grid427x432 : Covered 427 432 := pair grid427x429 grid429x432
end GoldbachEnergy
