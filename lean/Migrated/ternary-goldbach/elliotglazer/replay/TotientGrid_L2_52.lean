import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_2
import TotientGrid_L1_3
import TotientGrid_L1_4
import TotientGrid_L1_6
import TotientGrid_L1_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1133 : Nat.totient 1133 = 1020 := step (p := 11) (m := 103) (by decide +kernel) (by decide) phi103 (by decide +kernel)
theorem phi1135 : Nat.totient 1135 = 904 := step (p := 5) (m := 227) (by decide +kernel) (by decide) phi227 (by decide +kernel)
theorem phi1137 : Nat.totient 1137 = 756 := step (p := 3) (m := 379) (by decide +kernel) (by decide) phi379 (by decide +kernel)
theorem phi1139 : Nat.totient 1139 = 1056 := step (p := 17) (m := 67) (by decide +kernel) (by decide) phi67 (by decide +kernel)
theorem phi1141 : Nat.totient 1141 = 972 := step (p := 7) (m := 163) (by decide +kernel) (by decide) phi163 (by decide +kernel)
theorem phi1145 : Nat.totient 1145 = 912 := step (p := 5) (m := 229) (by decide +kernel) (by decide) phi229 (by decide +kernel)
theorem phi1147 : Nat.totient 1147 = 1080 := step (p := 31) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi1149 : Nat.totient 1149 = 764 := step (p := 3) (m := 383) (by decide +kernel) (by decide) phi383 (by decide +kernel)
end GoldbachEnergy
