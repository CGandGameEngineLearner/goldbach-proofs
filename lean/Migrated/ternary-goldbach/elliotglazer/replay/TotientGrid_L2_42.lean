import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_19
import TotientGrid_L1_2
import TotientGrid_L1_3
import TotientGrid_L1_4
import TotientGrid_L1_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi895 : Nat.totient 895 = 712 := step (p := 5) (m := 179) (by decide +kernel) (by decide) phi179 (by decide +kernel)
theorem phi899 : Nat.totient 899 = 840 := step (p := 29) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi901 : Nat.totient 901 = 832 := step (p := 17) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem phi905 : Nat.totient 905 = 720 := step (p := 5) (m := 181) (by decide +kernel) (by decide) phi181 (by decide +kernel)
theorem phi1814 : Nat.totient 1814 = 906 := step (p := 2) (m := 907) (by decide +kernel) (by decide) phi907 (by decide +kernel)
theorem phi1822 : Nat.totient 1822 = 910 := step (p := 2) (m := 911) (by decide +kernel) (by decide) phi911 (by decide +kernel)
theorem phi913 : Nat.totient 913 = 820 := step (p := 11) (m := 83) (by decide +kernel) (by decide) phi83 (by decide +kernel)
theorem phi917 : Nat.totient 917 = 780 := step (p := 7) (m := 131) (by decide +kernel) (by decide) phi131 (by decide +kernel)
end GoldbachEnergy
