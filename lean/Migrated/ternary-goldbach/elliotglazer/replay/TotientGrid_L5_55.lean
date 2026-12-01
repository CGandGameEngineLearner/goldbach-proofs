import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_34
import TotientGrid_L4_69
import TotientGrid_L4_70
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell963 : Covered 963 964 := singleton (i := 963) (by rw [show 2*963 = 1926 by decide, phi1926]; decide +kernel)
theorem cell964 : Covered 964 965 := singleton (i := 964) (by rw [show 2*964 = 1928 by decide, phi1928]; decide +kernel)
theorem phi1932 : Nat.totient 1932 = 528 := step (p := 2) (m := 966) (by decide +kernel) (by decide) phi966 (by decide +kernel)
theorem cell969 : Covered 969 970 := singleton (i := 969) (by rw [show 2*969 = 1938 by decide, phi1938]; decide +kernel)
theorem cell970 : Covered 970 971 := singleton (i := 970) (by rw [show 2*970 = 1940 by decide, phi1940]; decide +kernel)
theorem phi1950 : Nat.totient 1950 = 480 := step (p := 2) (m := 975) (by decide +kernel) (by decide) phi975 (by decide +kernel)
theorem cell978 : Covered 978 979 := singleton (i := 978) (by rw [show 2*978 = 1956 by decide, phi1956]; decide +kernel)
theorem cell981 : Covered 981 982 := singleton (i := 981) (by rw [show 2*981 = 1962 by decide, phi1962]; decide +kernel)
end GoldbachEnergy
