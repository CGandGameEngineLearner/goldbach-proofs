import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_28
import TotientGrid_L4_29
import TotientGrid_L4_57
import TotientGrid_L4_58
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell795 : Covered 795 796 := singleton (i := 795) (by rw [show 2*795 = 1590 by decide, phi1590]; decide +kernel)
theorem cell796 : Covered 796 797 := singleton (i := 796) (by rw [show 2*796 = 1592 by decide, phi1592]; decide +kernel)
theorem phi1596 : Nat.totient 1596 = 432 := step (p := 2) (m := 798) (by decide +kernel) (by decide) phi798 (by decide +kernel)
theorem cell801 : Covered 801 802 := singleton (i := 801) (by rw [show 2*801 = 1602 by decide, phi1602]; decide +kernel)
theorem phi1608 : Nat.totient 1608 = 528 := step (p := 2) (m := 804) (by decide +kernel) (by decide) phi804 (by decide +kernel)
theorem cell805 : Covered 805 806 := singleton (i := 805) (by rw [show 2*805 = 1610 by decide, phi1610]; decide +kernel)
theorem cell806 : Covered 806 807 := singleton (i := 806) (by rw [show 2*806 = 1612 by decide, phi1612]; decide +kernel)
theorem phi1616 : Nat.totient 1616 = 800 := step (p := 2) (m := 808) (by decide +kernel) (by decide) phi808 (by decide +kernel)
end GoldbachEnergy
