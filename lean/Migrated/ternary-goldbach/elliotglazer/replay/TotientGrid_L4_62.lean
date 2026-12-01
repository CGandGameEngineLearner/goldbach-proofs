import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_13
import TotientGrid_L3_31
import TotientGrid_L3_60
import TotientGrid_L3_61
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell866 : Covered 866 867 := singleton (i := 866) (by rw [show 2*866 = 1732 by decide, phi1732]; decide +kernel)
theorem phi1734 : Nat.totient 1734 = 544 := step (p := 2) (m := 867) (by decide +kernel) (by decide) phi867 (by decide +kernel)
theorem cell869 : Covered 869 870 := singleton (i := 869) (by rw [show 2*869 = 1738 by decide, phi1738]; decide +kernel)
theorem cell871 : Covered 871 872 := singleton (i := 871) (by rw [show 2*871 = 1742 by decide, phi1742]; decide +kernel)
theorem phi1746 : Nat.totient 1746 = 576 := step (p := 2) (m := 873) (by decide +kernel) (by decide) phi873 (by decide +kernel)
theorem phi1748 : Nat.totient 1748 = 792 := step (p := 2) (m := 874) (by decide +kernel) (by decide) phi874 (by decide +kernel)
theorem phi875 : Nat.totient 875 = 600 := step (p := 5) (m := 175) (by decide +kernel) (by decide) phi175 (by decide +kernel)
theorem cell878 : Covered 878 879 := singleton (i := 878) (by rw [show 2*878 = 1756 by decide, phi1756]; decide +kernel)
end GoldbachEnergy
