import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_18
import TotientGrid_L1_5
import TotientGrid_L1_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1646 : Nat.totient 1646 = 822 := step (p := 2) (m := 823) (by decide +kernel) (by decide) phi823 (by decide +kernel)
theorem phi1654 : Nat.totient 1654 = 826 := step (p := 2) (m := 827) (by decide +kernel) (by decide) phi827 (by decide +kernel)
theorem phi1658 : Nat.totient 1658 = 828 := step (p := 2) (m := 829) (by decide +kernel) (by decide) phi829 (by decide +kernel)
theorem phi831 : Nat.totient 831 = 552 := step (p := 3) (m := 277) (by decide +kernel) (by decide) phi277 (by decide +kernel)
theorem phi835 : Nat.totient 835 = 664 := step (p := 5) (m := 167) (by decide +kernel) (by decide) phi167 (by decide +kernel)
theorem phi1678 : Nat.totient 1678 = 838 := step (p := 2) (m := 839) (by decide +kernel) (by decide) phi839 (by decide +kernel)
theorem phi841 : Nat.totient 841 = 812 := step (p := 29) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi843 : Nat.totient 843 = 560 := step (p := 3) (m := 281) (by decide +kernel) (by decide) phi281 (by decide +kernel)
end GoldbachEnergy
