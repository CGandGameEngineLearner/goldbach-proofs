import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_33
import TotientGrid_L3_64
import TotientGrid_L3_65
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell921 : Covered 921 922 := singleton (i := 921) (by rw [show 2*921 = 1842 by decide, phi1842]; decide +kernel)
theorem cell922 : Covered 922 923 := singleton (i := 922) (by rw [show 2*922 = 1844 by decide, phi1844]; decide +kernel)
theorem cell923 : Covered 923 924 := singleton (i := 923) (by rw [show 2*923 = 1846 by decide, phi1846]; decide +kernel)
theorem phi1850 : Nat.totient 1850 = 720 := step (p := 2) (m := 925) (by decide +kernel) (by decide) phi925 (by decide +kernel)
theorem cell926 : Covered 926 927 := singleton (i := 926) (by rw [show 2*926 = 1852 by decide, phi1852]; decide +kernel)
theorem phi1854 : Nat.totient 1854 = 612 := step (p := 2) (m := 927) (by decide +kernel) (by decide) phi927 (by decide +kernel)
theorem phi1862 : Nat.totient 1862 = 756 := step (p := 2) (m := 931) (by decide +kernel) (by decide) phi931 (by decide +kernel)
theorem phi1864 : Nat.totient 1864 = 928 := step (p := 2) (m := 932) (by decide +kernel) (by decide) phi932 (by decide +kernel)
end GoldbachEnergy
