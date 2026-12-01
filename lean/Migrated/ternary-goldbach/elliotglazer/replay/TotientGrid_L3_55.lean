import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_13
import TotientGrid_L2_19
import TotientGrid_L2_36
import TotientGrid_L2_37
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi777 : Nat.totient 777 = 432 := step (p := 3) (m := 259) (by decide +kernel) (by decide) phi259 (by decide +kernel)
theorem phi1556 : Nat.totient 1556 = 776 := step (p := 2) (m := 778) (by decide +kernel) (by decide) phi778 (by decide +kernel)
theorem phi1558 : Nat.totient 1558 = 720 := step (p := 2) (m := 779) (by decide +kernel) (by decide) phi779 (by decide +kernel)
theorem phi1562 : Nat.totient 1562 = 700 := step (p := 2) (m := 781) (by decide +kernel) (by decide) phi781 (by decide +kernel)
theorem phi1570 : Nat.totient 1570 = 624 := step (p := 2) (m := 785) (by decide +kernel) (by decide) phi785 (by decide +kernel)
theorem cell787 : Covered 787 788 := singleton (i := 787) (by rw [show 2*787 = 1574 by decide, phi1574]; decide +kernel)
theorem phi1578 : Nat.totient 1578 = 524 := step (p := 2) (m := 789) (by decide +kernel) (by decide) phi789 (by decide +kernel)
theorem phi1582 : Nat.totient 1582 = 672 := step (p := 2) (m := 791) (by decide +kernel) (by decide) phi791 (by decide +kernel)
end GoldbachEnergy
