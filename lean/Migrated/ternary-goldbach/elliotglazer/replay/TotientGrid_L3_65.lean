import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_15
import TotientGrid_L2_22
import TotientGrid_L2_43
import TotientGrid_L2_7
import TotientGrid_L2_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi925 : Nat.totient 925 = 720 := step (p := 5) (m := 185) (by decide +kernel) (by decide) phi185 (by decide +kernel)
theorem phi1852 : Nat.totient 1852 = 924 := step (p := 2) (m := 926) (by decide +kernel) (by decide) phi926 (by decide +kernel)
theorem phi927 : Nat.totient 927 = 612 := step (p := 3) (m := 309) (by decide +kernel) (by decide) phi309 (by decide +kernel)
theorem cell929 : Covered 929 930 := singleton (i := 929) (by rw [show 2*929 = 1858 by decide, phi1858]; decide +kernel)
theorem phi931 : Nat.totient 931 = 756 := step (p := 7) (m := 133) (by decide +kernel) (by decide) phi133 (by decide +kernel)
theorem phi1866 : Nat.totient 1866 = 620 := step (p := 2) (m := 933) (by decide +kernel) (by decide) phi933 (by decide +kernel)
theorem phi1868 : Nat.totient 1868 = 932 := step (p := 2) (m := 934) (by decide +kernel) (by decide) phi934 (by decide +kernel)
theorem phi935 : Nat.totient 935 = 640 := step (p := 5) (m := 187) (by decide +kernel) (by decide) phi187 (by decide +kernel)
end GoldbachEnergy
