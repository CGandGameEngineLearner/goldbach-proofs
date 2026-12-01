import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_35
import TotientGrid_L3_67
import TotientGrid_L3_68
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1924 : Nat.totient 1924 = 864 := step (p := 2) (m := 962) (by decide +kernel) (by decide) phi962 (by decide +kernel)
theorem phi1926 : Nat.totient 1926 = 636 := step (p := 2) (m := 963) (by decide +kernel) (by decide) phi963 (by decide +kernel)
theorem phi1928 : Nat.totient 1928 = 960 := step (p := 2) (m := 964) (by decide +kernel) (by decide) phi964 (by decide +kernel)
theorem cell965 : Covered 965 966 := singleton (i := 965) (by rw [show 2*965 = 1930 by decide, phi1930]; decide +kernel)
theorem phi1938 : Nat.totient 1938 = 576 := step (p := 2) (m := 969) (by decide +kernel) (by decide) phi969 (by decide +kernel)
theorem phi1940 : Nat.totient 1940 = 768 := step (p := 2) (m := 970) (by decide +kernel) (by decide) phi970 (by decide +kernel)
theorem cell973 : Covered 973 974 := singleton (i := 973) (by rw [show 2*973 = 1946 by decide, phi1946]; decide +kernel)
theorem cell974 : Covered 974 975 := singleton (i := 974) (by rw [show 2*974 = 1948 by decide, phi1948]; decide +kernel)
end GoldbachEnergy
