import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_2
import TotientGrid_L1_20
import TotientGrid_L1_4
import TotientGrid_L1_5
import TotientGrid_L1_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi943 : Nat.totient 943 = 880 := step (p := 23) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem phi1894 : Nat.totient 1894 = 946 := step (p := 2) (m := 947) (by decide +kernel) (by decide) phi947 (by decide +kernel)
theorem phi949 : Nat.totient 949 = 864 := step (p := 13) (m := 73) (by decide +kernel) (by decide) phi73 (by decide +kernel)
theorem phi951 : Nat.totient 951 = 632 := step (p := 3) (m := 317) (by decide +kernel) (by decide) phi317 (by decide +kernel)
theorem phi1906 : Nat.totient 1906 = 952 := step (p := 2) (m := 953) (by decide +kernel) (by decide) phi953 (by decide +kernel)
theorem phi955 : Nat.totient 955 = 760 := step (p := 5) (m := 191) (by decide +kernel) (by decide) phi191 (by decide +kernel)
theorem phi959 : Nat.totient 959 = 816 := step (p := 7) (m := 137) (by decide +kernel) (by decide) phi137 (by decide +kernel)
theorem phi961 : Nat.totient 961 = 930 := step (p := 31) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
end GoldbachEnergy
