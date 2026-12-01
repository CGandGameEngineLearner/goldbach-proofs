import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_37
import TotientGrid_L5_29
import TotientGrid_L5_30
import TotientGrid_L5_31
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid523x525 : Covered 523 525 := pair cell523 cell524
theorem cell525 : Covered 525 526 := singleton (i := 525) (by rw [show 2*525 = 1050 by decide, phi1050]; decide +kernel)
theorem grid530x532 : Covered 530 532 := pair cell530 cell531
theorem cell532 : Covered 532 533 := singleton (i := 532) (by rw [show 2*532 = 1064 by decide, phi1064]; decide +kernel)
theorem cell536 : Covered 536 537 := singleton (i := 536) (by rw [show 2*536 = 1072 by decide, phi1072]; decide +kernel)
theorem cell546 : Covered 546 547 := singleton (i := 546) (by rw [show 2*546 = 1092 by decide, phi1092]; decide +kernel)
theorem grid548x550 : Covered 548 550 := pair cell548 cell549
theorem cell550 : Covered 550 551 := singleton (i := 550) (by rw [show 2*550 = 1100 by decide, phi1100]; decide +kernel)
end GoldbachEnergy
