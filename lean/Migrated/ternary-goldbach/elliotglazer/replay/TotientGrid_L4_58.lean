import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_29
import TotientGrid_L3_57
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1610 : Nat.totient 1610 = 528 := step (p := 2) (m := 805) (by decide +kernel) (by decide) phi805 (by decide +kernel)
theorem phi1612 : Nat.totient 1612 = 720 := step (p := 2) (m := 806) (by decide +kernel) (by decide) phi806 (by decide +kernel)
theorem cell807 : Covered 807 808 := singleton (i := 807) (by rw [show 2*807 = 1614 by decide, phi1614]; decide +kernel)
theorem cell813 : Covered 813 814 := singleton (i := 813) (by rw [show 2*813 = 1626 by decide, phi1626]; decide +kernel)
theorem phi1628 : Nat.totient 1628 = 720 := step (p := 2) (m := 814) (by decide +kernel) (by decide) phi814 (by decide +kernel)
theorem cell815 : Covered 815 816 := singleton (i := 815) (by rw [show 2*815 = 1630 by decide, phi1630]; decide +kernel)
theorem cell817 : Covered 817 818 := singleton (i := 817) (by rw [show 2*817 = 1634 by decide, phi1634]; decide +kernel)
theorem cell818 : Covered 818 819 := singleton (i := 818) (by rw [show 2*818 = 1636 by decide, phi1636]; decide +kernel)
end GoldbachEnergy
