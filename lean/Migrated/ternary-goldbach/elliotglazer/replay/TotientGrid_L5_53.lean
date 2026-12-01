import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_22
import TotientGrid_L4_33
import TotientGrid_L4_66
import TotientGrid_L4_67
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1860 : Nat.totient 1860 = 480 := step (p := 2) (m := 930) (by decide +kernel) (by decide) phi930 (by decide +kernel)
theorem cell931 : Covered 931 932 := singleton (i := 931) (by rw [show 2*931 = 1862 by decide, phi1862]; decide +kernel)
theorem cell932 : Covered 932 933 := singleton (i := 932) (by rw [show 2*932 = 1864 by decide, phi1864]; decide +kernel)
theorem cell935 : Covered 935 936 := singleton (i := 935) (by rw [show 2*935 = 1870 by decide, phi1870]; decide +kernel)
theorem cell938 : Covered 938 939 := singleton (i := 938) (by rw [show 2*938 = 1876 by decide, phi1876]; decide +kernel)
theorem phi1880 : Nat.totient 1880 = 736 := step (p := 2) (m := 940) (by decide +kernel) (by decide) phi940 (by decide +kernel)
theorem cell942 : Covered 942 943 := singleton (i := 942) (by rw [show 2*942 = 1884 by decide, phi1884]; decide +kernel)
theorem phi945 : Nat.totient 945 = 432 := step (p := 3) (m := 315) (by decide +kernel) (by decide) phi315 (by decide +kernel)
end GoldbachEnergy
