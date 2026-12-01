import Totient
import TotientGrid_L0_0
import TotientGrid_L1_19
import TotientGrid_L1_2
import TotientGrid_L1_20
import TotientGrid_L1_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1838 : Nat.totient 1838 = 918 := step (p := 2) (m := 919) (by decide +kernel) (by decide) phi919 (by decide +kernel)
theorem phi921 : Nat.totient 921 = 612 := step (p := 3) (m := 307) (by decide +kernel) (by decide) phi307 (by decide +kernel)
theorem phi923 : Nat.totient 923 = 840 := step (p := 13) (m := 71) (by decide +kernel) (by decide) phi71 (by decide +kernel)
theorem phi1858 : Nat.totient 1858 = 928 := step (p := 2) (m := 929) (by decide +kernel) (by decide) phi929 (by decide +kernel)
theorem phi933 : Nat.totient 933 = 620 := step (p := 3) (m := 311) (by decide +kernel) (by decide) phi311 (by decide +kernel)
theorem phi1874 : Nat.totient 1874 = 936 := step (p := 2) (m := 937) (by decide +kernel) (by decide) phi937 (by decide +kernel)
theorem phi939 : Nat.totient 939 = 624 := step (p := 3) (m := 313) (by decide +kernel) (by decide) phi313 (by decide +kernel)
theorem phi1882 : Nat.totient 1882 = 940 := step (p := 2) (m := 941) (by decide +kernel) (by decide) phi941 (by decide +kernel)
end GoldbachEnergy
