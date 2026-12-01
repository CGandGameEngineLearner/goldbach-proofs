import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_34
import TotientGrid_L3_65
import TotientGrid_L3_66
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell933 : Covered 933 934 := singleton (i := 933) (by rw [show 2*933 = 1866 by decide, phi1866]; decide +kernel)
theorem cell934 : Covered 934 935 := singleton (i := 934) (by rw [show 2*934 = 1868 by decide, phi1868]; decide +kernel)
theorem phi1870 : Nat.totient 1870 = 640 := step (p := 2) (m := 935) (by decide +kernel) (by decide) phi935 (by decide +kernel)
theorem phi1876 : Nat.totient 1876 = 792 := step (p := 2) (m := 938) (by decide +kernel) (by decide) phi938 (by decide +kernel)
theorem cell939 : Covered 939 940 := singleton (i := 939) (by rw [show 2*939 = 1878 by decide, phi1878]; decide +kernel)
theorem phi1884 : Nat.totient 1884 = 624 := step (p := 2) (m := 942) (by decide +kernel) (by decide) phi942 (by decide +kernel)
theorem cell943 : Covered 943 944 := singleton (i := 943) (by rw [show 2*943 = 1886 by decide, phi1886]; decide +kernel)
theorem phi1892 : Nat.totient 1892 = 840 := step (p := 2) (m := 946) (by decide +kernel) (by decide) phi946 (by decide +kernel)
end GoldbachEnergy
