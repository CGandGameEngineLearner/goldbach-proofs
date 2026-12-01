import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_32
import TotientGrid_L3_61
import TotientGrid_L3_62
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell879 : Covered 879 880 := singleton (i := 879) (by rw [show 2*879 = 1758 by decide, phi1758]; decide +kernel)
theorem phi1770 : Nat.totient 1770 = 464 := step (p := 2) (m := 885) (by decide +kernel) (by decide) phi885 (by decide +kernel)
theorem cell886 : Covered 886 887 := singleton (i := 886) (by rw [show 2*886 = 1772 by decide, phi1772]; decide +kernel)
theorem cell889 : Covered 889 890 := singleton (i := 889) (by rw [show 2*889 = 1778 by decide, phi1778]; decide +kernel)
theorem phi1780 : Nat.totient 1780 = 704 := step (p := 2) (m := 890) (by decide +kernel) (by decide) phi890 (by decide +kernel)
theorem phi1784 : Nat.totient 1784 = 888 := step (p := 2) (m := 892) (by decide +kernel) (by decide) phi892 (by decide +kernel)
theorem cell893 : Covered 893 894 := singleton (i := 893) (by rw [show 2*893 = 1786 by decide, phi1786]; decide +kernel)
theorem phi1788 : Nat.totient 1788 = 592 := step (p := 2) (m := 894) (by decide +kernel) (by decide) phi894 (by decide +kernel)
end GoldbachEnergy
