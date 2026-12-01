import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_27
import TotientGrid_L4_25
import TotientGrid_L4_26
import TotientGrid_L5_10
import TotientGrid_L5_20
import TotientGrid_L5_21
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid357x359 : Covered 357 359 := pair cell357 cell358
theorem grid362x364 : Covered 362 364 := pair cell362 cell363
theorem cell364 : Covered 364 365 := singleton (i := 364) (by rw [show 2*364 = 728 by decide, phi728]; decide +kernel)
theorem grid366x368 : Covered 366 368 := pair cell366 cell367
theorem phi736 : Nat.totient 736 = 352 := step (p := 2) (m := 368) (by decide +kernel) (by decide) phi368 (by decide +kernel)
theorem cell372 : Covered 372 373 := singleton (i := 372) (by rw [show 2*372 = 744 by decide, phi744]; decide +kernel)
theorem grid373x375 : Covered 373 375 := pair cell373 cell374
theorem cell375 : Covered 375 376 := singleton (i := 375) (by rw [show 2*375 = 750 by decide, phi750]; decide +kernel)
end GoldbachEnergy
