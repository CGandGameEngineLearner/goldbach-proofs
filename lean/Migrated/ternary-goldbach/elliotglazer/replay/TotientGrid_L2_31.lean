import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_15
import TotientGrid_L1_2
import TotientGrid_L1_4
import TotientGrid_L1_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi649 : Nat.totient 649 = 580 := step (p := 11) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem phi1306 : Nat.totient 1306 = 652 := step (p := 2) (m := 653) (by decide +kernel) (by decide) phi653 (by decide +kernel)
theorem phi655 : Nat.totient 655 = 520 := step (p := 5) (m := 131) (by decide +kernel) (by decide) phi131 (by decide +kernel)
theorem phi1318 : Nat.totient 1318 = 658 := step (p := 2) (m := 659) (by decide +kernel) (by decide) phi659 (by decide +kernel)
theorem phi1322 : Nat.totient 1322 = 660 := step (p := 2) (m := 661) (by decide +kernel) (by decide) phi661 (by decide +kernel)
theorem phi667 : Nat.totient 667 = 616 := step (p := 23) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi669 : Nat.totient 669 = 444 := step (p := 3) (m := 223) (by decide +kernel) (by decide) phi223 (by decide +kernel)
theorem phi671 : Nat.totient 671 = 600 := step (p := 11) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
end GoldbachEnergy
