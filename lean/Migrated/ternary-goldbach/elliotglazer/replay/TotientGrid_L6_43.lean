import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_65
import TotientGrid_L4_66
import TotientGrid_L4_67
import TotientGrid_L5_26
import TotientGrid_L5_52
import TotientGrid_L5_53
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell910 : Covered 910 911 := singleton (i := 910) (by rw [show 2*910 = 1820 by decide, phi1820]; decide +kernel)
theorem grid914x916 : Covered 914 916 := pair cell914 cell915
theorem phi1836 : Nat.totient 1836 = 576 := step (p := 2) (m := 918) (by decide +kernel) (by decide) phi918 (by decide +kernel)
theorem phi1840 : Nat.totient 1840 = 704 := step (p := 2) (m := 920) (by decide +kernel) (by decide) phi920 (by decide +kernel)
theorem phi1848 : Nat.totient 1848 = 480 := step (p := 2) (m := 924) (by decide +kernel) (by decide) phi924 (by decide +kernel)
theorem grid926x928 : Covered 926 928 := pair cell926 cell927
theorem cell930 : Covered 930 931 := singleton (i := 930) (by rw [show 2*930 = 1860 by decide, phi1860]; decide +kernel)
theorem grid932x934 : Covered 932 934 := pair cell932 cell933
end GoldbachEnergy
