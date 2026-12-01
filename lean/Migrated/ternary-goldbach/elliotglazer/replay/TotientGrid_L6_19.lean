import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_31
import TotientGrid_L4_30
import TotientGrid_L4_31
import TotientGrid_L5_12
import TotientGrid_L5_23
import TotientGrid_L5_24
import TotientGrid_L5_25
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid422x424 : Covered 422 424 := pair cell422 cell423
theorem cell424 : Covered 424 425 := singleton (i := 424) (by rw [show 2*424 = 848 by decide, phi848]; decide +kernel)
theorem grid425x427 : Covered 425 427 := pair cell425 cell426
theorem grid427x429 : Covered 427 429 := pair cell427 cell428
theorem grid430x432 : Covered 430 432 := pair cell430 cell431
theorem grid435x437 : Covered 435 437 := pair cell435 cell436
theorem grid437x439 : Covered 437 439 := pair cell437 cell438
theorem phi880 : Nat.totient 880 = 320 := step (p := 2) (m := 440) (by decide +kernel) (by decide) phi440 (by decide +kernel)
end GoldbachEnergy
