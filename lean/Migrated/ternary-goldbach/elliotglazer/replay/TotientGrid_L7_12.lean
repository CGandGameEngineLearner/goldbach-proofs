import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_25
import TotientGrid_L4_26
import TotientGrid_L6_15
import TotientGrid_L6_16
import TotientGrid_L6_17
import TotientGrid_L6_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid355x359 : Covered 355 359 := pair grid355x357 grid357x359
theorem phi720 : Nat.totient 720 = 192 := step (p := 2) (m := 360) (by decide +kernel) (by decide) phi360 (by decide +kernel)
theorem grid361x364 : Covered 361 364 := pair cell361 grid362x364
theorem grid364x366 : Covered 364 366 := pair cell364 cell365
theorem cell368 : Covered 368 369 := singleton (i := 368) (by rw [show 2*368 = 736 by decide, phi736]; decide +kernel)
theorem grid371x373 : Covered 371 373 := pair cell371 cell372
theorem grid375x377 : Covered 375 377 := pair cell375 cell376
theorem cell378 : Covered 378 379 := singleton (i := 378) (by rw [show 2*378 = 756 by decide, phi756]; decide +kernel)
end GoldbachEnergy
