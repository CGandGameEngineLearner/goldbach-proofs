import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_20
import TotientGrid_L2_38
import TotientGrid_L2_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi805 : Nat.totient 805 = 528 := step (p := 5) (m := 161) (by decide +kernel) (by decide) phi161 (by decide +kernel)
theorem phi1614 : Nat.totient 1614 = 536 := step (p := 2) (m := 807) (by decide +kernel) (by decide) phi807 (by decide +kernel)
theorem cell809 : Covered 809 810 := singleton (i := 809) (by rw [show 2*809 = 1618 by decide, phi1618]; decide +kernel)
theorem cell811 : Covered 811 812 := singleton (i := 811) (by rw [show 2*811 = 1622 by decide, phi1622]; decide +kernel)
theorem phi1626 : Nat.totient 1626 = 540 := step (p := 2) (m := 813) (by decide +kernel) (by decide) phi813 (by decide +kernel)
theorem phi1630 : Nat.totient 1630 = 648 := step (p := 2) (m := 815) (by decide +kernel) (by decide) phi815 (by decide +kernel)
theorem phi1634 : Nat.totient 1634 = 756 := step (p := 2) (m := 817) (by decide +kernel) (by decide) phi817 (by decide +kernel)
theorem phi1636 : Nat.totient 1636 = 816 := step (p := 2) (m := 818) (by decide +kernel) (by decide) phi818 (by decide +kernel)
end GoldbachEnergy
