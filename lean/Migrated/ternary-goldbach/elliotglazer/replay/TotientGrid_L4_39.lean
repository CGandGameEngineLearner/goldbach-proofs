import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_20
import TotientGrid_L3_38
import TotientGrid_L3_39
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1078 : Nat.totient 1078 = 420 := step (p := 2) (m := 539) (by decide +kernel) (by decide) phi539 (by decide +kernel)
theorem cell542 : Covered 542 543 := singleton (i := 542) (by rw [show 2*542 = 1084 by decide, phi1084]; decide +kernel)
theorem cell543 : Covered 543 544 := singleton (i := 543) (by rw [show 2*543 = 1086 by decide, phi1086]; decide +kernel)
theorem cell545 : Covered 545 546 := singleton (i := 545) (by rw [show 2*545 = 1090 by decide, phi1090]; decide +kernel)
theorem phi1096 : Nat.totient 1096 = 544 := step (p := 2) (m := 548) (by decide +kernel) (by decide) phi548 (by decide +kernel)
theorem phi1098 : Nat.totient 1098 = 360 := step (p := 2) (m := 549) (by decide +kernel) (by decide) phi549 (by decide +kernel)
theorem cell551 : Covered 551 552 := singleton (i := 551) (by rw [show 2*551 = 1102 by decide, phi1102]; decide +kernel)
theorem cell553 : Covered 553 554 := singleton (i := 553) (by rw [show 2*553 = 1106 by decide, phi1106]; decide +kernel)
end GoldbachEnergy
