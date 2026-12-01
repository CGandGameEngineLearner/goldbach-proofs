import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_2
import TotientGrid_L1_21
import TotientGrid_L1_5
import TotientGrid_L1_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi989 : Nat.totient 989 = 924 := step (p := 23) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi1982 : Nat.totient 1982 = 990 := step (p := 2) (m := 991) (by decide +kernel) (by decide) phi991 (by decide +kernel)
theorem phi993 : Nat.totient 993 = 660 := step (p := 3) (m := 331) (by decide +kernel) (by decide) phi331 (by decide +kernel)
theorem phi995 : Nat.totient 995 = 792 := step (p := 5) (m := 199) (by decide +kernel) (by decide) phi199 (by decide +kernel)
theorem phi1994 : Nat.totient 1994 = 996 := step (p := 2) (m := 997) (by decide +kernel) (by decide) phi997 (by decide +kernel)
theorem phi1003 : Nat.totient 1003 = 928 := step (p := 17) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem phi1007 : Nat.totient 1007 = 936 := step (p := 19) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem phi2018 : Nat.totient 2018 = 1008 := step (p := 2) (m := 1009) (by decide +kernel) (by decide) phi1009 (by decide +kernel)
end GoldbachEnergy
