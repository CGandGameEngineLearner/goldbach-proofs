import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_15
import TotientGrid_L2_22
import TotientGrid_L2_42
import TotientGrid_L2_43
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1826 : Nat.totient 1826 = 820 := step (p := 2) (m := 913) (by decide +kernel) (by decide) phi913 (by decide +kernel)
theorem phi1828 : Nat.totient 1828 = 912 := step (p := 2) (m := 914) (by decide +kernel) (by decide) phi914 (by decide +kernel)
theorem phi915 : Nat.totient 915 = 480 := step (p := 3) (m := 305) (by decide +kernel) (by decide) phi305 (by decide +kernel)
theorem phi1834 : Nat.totient 1834 = 780 := step (p := 2) (m := 917) (by decide +kernel) (by decide) phi917 (by decide +kernel)
theorem cell919 : Covered 919 920 := singleton (i := 919) (by rw [show 2*919 = 1838 by decide, phi1838]; decide +kernel)
theorem phi1842 : Nat.totient 1842 = 612 := step (p := 2) (m := 921) (by decide +kernel) (by decide) phi921 (by decide +kernel)
theorem phi1844 : Nat.totient 1844 = 920 := step (p := 2) (m := 922) (by decide +kernel) (by decide) phi922 (by decide +kernel)
theorem phi1846 : Nat.totient 1846 = 840 := step (p := 2) (m := 923) (by decide +kernel) (by decide) phi923 (by decide +kernel)
end GoldbachEnergy
