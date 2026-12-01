import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_34
import TotientGrid_L4_67
import TotientGrid_L4_68
import TotientGrid_L4_69
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell946 : Covered 946 947 := singleton (i := 946) (by rw [show 2*946 = 1892 by decide, phi1892]; decide +kernel)
theorem phi1896 : Nat.totient 1896 = 624 := step (p := 2) (m := 948) (by decide +kernel) (by decide) phi948 (by decide +kernel)
theorem phi1900 : Nat.totient 1900 = 720 := step (p := 2) (m := 950) (by decide +kernel) (by decide) phi950 (by decide +kernel)
theorem phi1908 : Nat.totient 1908 = 624 := step (p := 2) (m := 954) (by decide +kernel) (by decide) phi954 (by decide +kernel)
theorem cell956 : Covered 956 957 := singleton (i := 956) (by rw [show 2*956 = 1912 by decide, phi1912]; decide +kernel)
theorem cell957 : Covered 957 958 := singleton (i := 957) (by rw [show 2*957 = 1914 by decide, phi1914]; decide +kernel)
theorem grid958x960 : Covered 958 960 := pair cell958 cell959
theorem cell962 : Covered 962 963 := singleton (i := 962) (by rw [show 2*962 = 1924 by decide, phi1924]; decide +kernel)
end GoldbachEnergy
