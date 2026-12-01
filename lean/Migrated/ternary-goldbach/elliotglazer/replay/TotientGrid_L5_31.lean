import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_39
import TotientGrid_L4_19
import TotientGrid_L4_39
import TotientGrid_L4_40
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid541x543 : Covered 541 543 := pair cell541 cell542
theorem phi1092 : Nat.totient 1092 = 288 := step (p := 2) (m := 546) (by decide +kernel) (by decide) phi546 (by decide +kernel)
theorem cell548 : Covered 548 549 := singleton (i := 548) (by rw [show 2*548 = 1096 by decide, phi1096]; decide +kernel)
theorem cell549 : Covered 549 550 := singleton (i := 549) (by rw [show 2*549 = 1098 by decide, phi1098]; decide +kernel)
theorem phi1100 : Nat.totient 1100 = 400 := step (p := 2) (m := 550) (by decide +kernel) (by decide) phi550 (by decide +kernel)
theorem grid553x555 : Covered 553 555 := pair cell553 cell554
theorem cell555 : Covered 555 556 := singleton (i := 555) (by rw [show 2*555 = 1110 by decide, phi1110]; decide +kernel)
theorem cell556 : Covered 556 557 := singleton (i := 556) (by rw [show 2*556 = 1112 by decide, phi1112]; decide +kernel)
end GoldbachEnergy
