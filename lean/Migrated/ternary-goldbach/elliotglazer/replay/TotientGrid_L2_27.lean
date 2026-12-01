import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_12
import TotientGrid_L1_13
import TotientGrid_L1_2
import TotientGrid_L1_3
import TotientGrid_L1_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi553 : Nat.totient 553 = 468 := step (p := 7) (m := 79) (by decide +kernel) (by decide) phi79 (by decide +kernel)
theorem phi1114 : Nat.totient 1114 = 556 := step (p := 2) (m := 557) (by decide +kernel) (by decide) phi557 (by decide +kernel)
theorem phi559 : Nat.totient 559 = 504 := step (p := 13) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi1126 : Nat.totient 1126 = 562 := step (p := 2) (m := 563) (by decide +kernel) (by decide) phi563 (by decide +kernel)
theorem phi565 : Nat.totient 565 = 448 := step (p := 5) (m := 113) (by decide +kernel) (by decide) phi113 (by decide +kernel)
theorem phi1138 : Nat.totient 1138 = 568 := step (p := 2) (m := 569) (by decide +kernel) (by decide) phi569 (by decide +kernel)
theorem phi1142 : Nat.totient 1142 = 570 := step (p := 2) (m := 571) (by decide +kernel) (by decide) phi571 (by decide +kernel)
theorem phi573 : Nat.totient 573 = 380 := step (p := 3) (m := 191) (by decide +kernel) (by decide) phi191 (by decide +kernel)
end GoldbachEnergy
