import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_60
import TotientGrid_L4_31
import TotientGrid_L4_61
import TotientGrid_L4_62
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1716 : Nat.totient 1716 = 480 := step (p := 2) (m := 858) (by decide +kernel) (by decide) phi858 (by decide +kernel)
theorem phi1720 : Nat.totient 1720 = 672 := step (p := 2) (m := 860) (by decide +kernel) (by decide) phi860 (by decide +kernel)
theorem cell861 : Covered 861 862 := singleton (i := 861) (by rw [show 2*861 = 1722 by decide, phi1722]; decide +kernel)
theorem grid862x864 : Covered 862 864 := pair cell862 cell863
theorem cell867 : Covered 867 868 := singleton (i := 867) (by rw [show 2*867 = 1734 by decide, phi1734]; decide +kernel)
theorem phi1736 : Nat.totient 1736 = 720 := step (p := 2) (m := 868) (by decide +kernel) (by decide) phi868 (by decide +kernel)
theorem phi1740 : Nat.totient 1740 = 448 := step (p := 2) (m := 870) (by decide +kernel) (by decide) phi870 (by decide +kernel)
theorem phi1744 : Nat.totient 1744 = 864 := step (p := 2) (m := 872) (by decide +kernel) (by decide) phi872 (by decide +kernel)
end GoldbachEnergy
