import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_20
import TotientGrid_L2_38
import TotientGrid_L2_39
import TotientGrid_L2_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell821 : Covered 821 822 := singleton (i := 821) (by rw [show 2*821 = 1642 by decide, phi1642]; decide +kernel)
theorem cell823 : Covered 823 824 := singleton (i := 823) (by rw [show 2*823 = 1646 by decide, phi1646]; decide +kernel)
theorem cell827 : Covered 827 828 := singleton (i := 827) (by rw [show 2*827 = 1654 by decide, phi1654]; decide +kernel)
theorem cell829 : Covered 829 830 := singleton (i := 829) (by rw [show 2*829 = 1658 by decide, phi1658]; decide +kernel)
theorem phi1662 : Nat.totient 1662 = 552 := step (p := 2) (m := 831) (by decide +kernel) (by decide) phi831 (by decide +kernel)
theorem phi833 : Nat.totient 833 = 672 := step (p := 7) (m := 119) (by decide +kernel) (by decide) phi119 (by decide +kernel)
theorem phi1670 : Nat.totient 1670 = 664 := step (p := 2) (m := 835) (by decide +kernel) (by decide) phi835 (by decide +kernel)
theorem phi1676 : Nat.totient 1676 = 836 := step (p := 2) (m := 838) (by decide +kernel) (by decide) phi838 (by decide +kernel)
end GoldbachEnergy
