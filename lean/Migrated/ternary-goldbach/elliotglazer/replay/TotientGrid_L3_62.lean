import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_15
import TotientGrid_L2_21
import TotientGrid_L2_41
import TotientGrid_L2_42
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell883 : Covered 883 884 := singleton (i := 883) (by rw [show 2*883 = 1766 by decide, phi1766]; decide +kernel)
theorem phi885 : Nat.totient 885 = 464 := step (p := 3) (m := 295) (by decide +kernel) (by decide) phi295 (by decide +kernel)
theorem phi1772 : Nat.totient 1772 = 884 := step (p := 2) (m := 886) (by decide +kernel) (by decide) phi886 (by decide +kernel)
theorem cell887 : Covered 887 888 := singleton (i := 887) (by rw [show 2*887 = 1774 by decide, phi1774]; decide +kernel)
theorem phi1778 : Nat.totient 1778 = 756 := step (p := 2) (m := 889) (by decide +kernel) (by decide) phi889 (by decide +kernel)
theorem phi1786 : Nat.totient 1786 = 828 := step (p := 2) (m := 893) (by decide +kernel) (by decide) phi893 (by decide +kernel)
theorem phi1790 : Nat.totient 1790 = 712 := step (p := 2) (m := 895) (by decide +kernel) (by decide) phi895 (by decide +kernel)
theorem phi897 : Nat.totient 897 = 528 := step (p := 3) (m := 299) (by decide +kernel) (by decide) phi299 (by decide +kernel)
end GoldbachEnergy
