import Totient
import TotientGrid_L0_0
import TotientGrid_L1_2
import TotientGrid_L1_23
import TotientGrid_L1_24
import TotientGrid_L1_3
import TotientGrid_L1_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2302 : Nat.totient 2302 = 1150 := step (p := 2) (m := 1151) (by decide +kernel) (by decide) phi1151 (by decide +kernel)
theorem phi2306 : Nat.totient 2306 = 1152 := step (p := 2) (m := 1153) (by decide +kernel) (by decide) phi1153 (by decide +kernel)
theorem phi1157 : Nat.totient 1157 = 1056 := step (p := 13) (m := 89) (by decide +kernel) (by decide) phi89 (by decide +kernel)
theorem phi1159 : Nat.totient 1159 = 1080 := step (p := 19) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
theorem phi2326 : Nat.totient 2326 = 1162 := step (p := 2) (m := 1163) (by decide +kernel) (by decide) phi1163 (by decide +kernel)
theorem phi1165 : Nat.totient 1165 = 928 := step (p := 5) (m := 233) (by decide +kernel) (by decide) phi233 (by decide +kernel)
end GoldbachEnergy
