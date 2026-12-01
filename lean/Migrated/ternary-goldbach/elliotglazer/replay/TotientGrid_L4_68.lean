import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_34
import TotientGrid_L3_66
import TotientGrid_L3_67
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell949 : Covered 949 950 := singleton (i := 949) (by rw [show 2*949 = 1898 by decide, phi1898]; decide +kernel)
theorem cell951 : Covered 951 952 := singleton (i := 951) (by rw [show 2*951 = 1902 by decide, phi1902]; decide +kernel)
theorem cell955 : Covered 955 956 := singleton (i := 955) (by rw [show 2*955 = 1910 by decide, phi1910]; decide +kernel)
theorem phi1912 : Nat.totient 1912 = 952 := step (p := 2) (m := 956) (by decide +kernel) (by decide) phi956 (by decide +kernel)
theorem phi1914 : Nat.totient 1914 = 560 := step (p := 2) (m := 957) (by decide +kernel) (by decide) phi957 (by decide +kernel)
theorem cell958 : Covered 958 959 := singleton (i := 958) (by rw [show 2*958 = 1916 by decide, phi1916]; decide +kernel)
theorem cell959 : Covered 959 960 := singleton (i := 959) (by rw [show 2*959 = 1918 by decide, phi1918]; decide +kernel)
theorem cell961 : Covered 961 962 := singleton (i := 961) (by rw [show 2*961 = 1922 by decide, phi1922]; decide +kernel)
end GoldbachEnergy
