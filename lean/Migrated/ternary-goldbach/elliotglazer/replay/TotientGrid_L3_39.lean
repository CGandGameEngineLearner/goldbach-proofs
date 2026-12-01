import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_14
import TotientGrid_L2_26
import TotientGrid_L2_27
import TotientGrid_L2_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell541 : Covered 541 542 := singleton (i := 541) (by rw [show 2*541 = 1082 by decide, phi1082]; decide +kernel)
theorem phi1084 : Nat.totient 1084 = 540 := step (p := 2) (m := 542) (by decide +kernel) (by decide) phi542 (by decide +kernel)
theorem phi1086 : Nat.totient 1086 = 360 := step (p := 2) (m := 543) (by decide +kernel) (by decide) phi543 (by decide +kernel)
theorem phi1090 : Nat.totient 1090 = 432 := step (p := 2) (m := 545) (by decide +kernel) (by decide) phi545 (by decide +kernel)
theorem cell547 : Covered 547 548 := singleton (i := 547) (by rw [show 2*547 = 1094 by decide, phi1094]; decide +kernel)
theorem phi549 : Nat.totient 549 = 360 := step (p := 3) (m := 183) (by decide +kernel) (by decide) phi183 (by decide +kernel)
theorem phi1102 : Nat.totient 1102 = 504 := step (p := 2) (m := 551) (by decide +kernel) (by decide) phi551 (by decide +kernel)
theorem phi1106 : Nat.totient 1106 = 468 := step (p := 2) (m := 553) (by decide +kernel) (by decide) phi553 (by decide +kernel)
end GoldbachEnergy
