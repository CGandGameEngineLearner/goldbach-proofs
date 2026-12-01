import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_21
import TotientGrid_L4_32
import TotientGrid_L4_63
import TotientGrid_L4_64
import TotientGrid_L4_65
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi891 : Nat.totient 891 = 540 := step (p := 3) (m := 297) (by decide +kernel) (by decide) phi297 (by decide +kernel)
theorem cell892 : Covered 892 893 := singleton (i := 892) (by rw [show 2*892 = 1784 by decide, phi1784]; decide +kernel)
theorem cell894 : Covered 894 895 := singleton (i := 894) (by rw [show 2*894 = 1788 by decide, phi1788]; decide +kernel)
theorem cell897 : Covered 897 898 := singleton (i := 897) (by rw [show 2*897 = 1794 by decide, phi1794]; decide +kernel)
theorem cell902 : Covered 902 903 := singleton (i := 902) (by rw [show 2*902 = 1804 by decide, phi1804]; decide +kernel)
theorem cell903 : Covered 903 904 := singleton (i := 903) (by rw [show 2*903 = 1806 by decide, phi1806]; decide +kernel)
theorem phi1808 : Nat.totient 1808 = 896 := step (p := 2) (m := 904) (by decide +kernel) (by decide) phi904 (by decide +kernel)
theorem cell906 : Covered 906 907 := singleton (i := 906) (by rw [show 2*906 = 1812 by decide, phi1812]; decide +kernel)
end GoldbachEnergy
