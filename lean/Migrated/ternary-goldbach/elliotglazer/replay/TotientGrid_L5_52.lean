import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_33
import TotientGrid_L4_65
import TotientGrid_L4_66
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell908 : Covered 908 909 := singleton (i := 908) (by rw [show 2*908 = 1816 by decide, phi1816]; decide +kernel)
theorem cell909 : Covered 909 910 := singleton (i := 909) (by rw [show 2*909 = 1818 by decide, phi1818]; decide +kernel)
theorem phi1820 : Nat.totient 1820 = 576 := step (p := 2) (m := 910) (by decide +kernel) (by decide) phi910 (by decide +kernel)
theorem cell915 : Covered 915 916 := singleton (i := 915) (by rw [show 2*915 = 1830 by decide, phi1830]; decide +kernel)
theorem cell916 : Covered 916 917 := singleton (i := 916) (by rw [show 2*916 = 1832 by decide, phi1832]; decide +kernel)
theorem grid921x923 : Covered 921 923 := pair cell921 cell922
theorem cell925 : Covered 925 926 := singleton (i := 925) (by rw [show 2*925 = 1850 by decide, phi1850]; decide +kernel)
theorem cell927 : Covered 927 928 := singleton (i := 927) (by rw [show 2*927 = 1854 by decide, phi1854]; decide +kernel)
end GoldbachEnergy
