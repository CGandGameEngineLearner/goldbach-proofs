import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_16
import TotientGrid_L2_23
import TotientGrid_L2_24
import TotientGrid_L2_45
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi969 : Nat.totient 969 = 576 := step (p := 3) (m := 323) (by decide +kernel) (by decide) phi323 (by decide +kernel)
theorem cell971 : Covered 971 972 := singleton (i := 971) (by rw [show 2*971 = 1942 by decide, phi1942]; decide +kernel)
theorem phi1946 : Nat.totient 1946 = 828 := step (p := 2) (m := 973) (by decide +kernel) (by decide) phi973 (by decide +kernel)
theorem phi1948 : Nat.totient 1948 = 972 := step (p := 2) (m := 974) (by decide +kernel) (by decide) phi974 (by decide +kernel)
theorem cell977 : Covered 977 978 := singleton (i := 977) (by rw [show 2*977 = 1954 by decide, phi1954]; decide +kernel)
theorem phi1958 : Nat.totient 1958 = 880 := step (p := 2) (m := 979) (by decide +kernel) (by decide) phi979 (by decide +kernel)
theorem phi981 : Nat.totient 981 = 648 := step (p := 3) (m := 327) (by decide +kernel) (by decide) phi327 (by decide +kernel)
theorem phi1964 : Nat.totient 1964 = 980 := step (p := 2) (m := 982) (by decide +kernel) (by decide) phi982 (by decide +kernel)
end GoldbachEnergy
