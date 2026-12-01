import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_19
import TotientGrid_L4_37
import TotientGrid_L4_38
import TotientGrid_L4_39
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid526x528 : Covered 526 528 := pair cell526 cell527
theorem cell530 : Covered 530 531 := singleton (i := 530) (by rw [show 2*530 = 1060 by decide, phi1060]; decide +kernel)
theorem cell531 : Covered 531 532 := singleton (i := 531) (by rw [show 2*531 = 1062 by decide, phi1062]; decide +kernel)
theorem phi1064 : Nat.totient 1064 = 432 := step (p := 2) (m := 532) (by decide +kernel) (by decide) phi532 (by decide +kernel)
theorem cell534 : Covered 534 535 := singleton (i := 534) (by rw [show 2*534 = 1068 by decide, phi1068]; decide +kernel)
theorem phi1072 : Nat.totient 1072 = 528 := step (p := 2) (m := 536) (by decide +kernel) (by decide) phi536 (by decide +kernel)
theorem grid537x539 : Covered 537 539 := pair cell537 cell538
theorem cell539 : Covered 539 540 := singleton (i := 539) (by rw [show 2*539 = 1078 by decide, phi1078]; decide +kernel)
end GoldbachEnergy
