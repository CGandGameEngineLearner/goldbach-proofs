import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_19
import TotientGrid_L3_28
import TotientGrid_L3_29
import TotientGrid_L3_55
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1564 : Nat.totient 1564 = 704 := step (p := 2) (m := 782) (by decide +kernel) (by decide) phi782 (by decide +kernel)
theorem phi783 : Nat.totient 783 = 504 := step (p := 3) (m := 261) (by decide +kernel) (by decide) phi261 (by decide +kernel)
theorem cell785 : Covered 785 786 := singleton (i := 785) (by rw [show 2*785 = 1570 by decide, phi1570]; decide +kernel)
theorem phi1572 : Nat.totient 1572 = 520 := step (p := 2) (m := 786) (by decide +kernel) (by decide) phi786 (by decide +kernel)
theorem phi1576 : Nat.totient 1576 = 784 := step (p := 2) (m := 788) (by decide +kernel) (by decide) phi788 (by decide +kernel)
theorem cell789 : Covered 789 790 := singleton (i := 789) (by rw [show 2*789 = 1578 by decide, phi1578]; decide +kernel)
theorem phi1580 : Nat.totient 1580 = 624 := step (p := 2) (m := 790) (by decide +kernel) (by decide) phi790 (by decide +kernel)
theorem cell791 : Covered 791 792 := singleton (i := 791) (by rw [show 2*791 = 1582 by decide, phi1582]; decide +kernel)
end GoldbachEnergy
