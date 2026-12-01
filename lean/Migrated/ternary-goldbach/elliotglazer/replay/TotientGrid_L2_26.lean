import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_12
import TotientGrid_L1_3
import TotientGrid_L1_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi533 : Nat.totient 533 = 480 := step (p := 13) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem phi535 : Nat.totient 535 = 424 := step (p := 5) (m := 107) (by decide +kernel) (by decide) phi107 (by decide +kernel)
theorem phi537 : Nat.totient 537 = 356 := step (p := 3) (m := 179) (by decide +kernel) (by decide) phi179 (by decide +kernel)
theorem phi1082 : Nat.totient 1082 = 540 := step (p := 2) (m := 541) (by decide +kernel) (by decide) phi541 (by decide +kernel)
theorem phi543 : Nat.totient 543 = 360 := step (p := 3) (m := 181) (by decide +kernel) (by decide) phi181 (by decide +kernel)
theorem phi545 : Nat.totient 545 = 432 := step (p := 5) (m := 109) (by decide +kernel) (by decide) phi109 (by decide +kernel)
theorem phi1094 : Nat.totient 1094 = 546 := step (p := 2) (m := 547) (by decide +kernel) (by decide) phi547 (by decide +kernel)
theorem phi551 : Nat.totient 551 = 504 := step (p := 19) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
end GoldbachEnergy
