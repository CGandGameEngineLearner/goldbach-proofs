import Totient
import TotientGrid_L0_0
import TotientGrid_L1_2
import TotientGrid_L1_22
import TotientGrid_L1_23
import TotientGrid_L1_4
import TotientGrid_L1_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1081 : Nat.totient 1081 = 1012 := step (p := 23) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem phi2174 : Nat.totient 2174 = 1086 := step (p := 2) (m := 1087) (by decide +kernel) (by decide) phi1087 (by decide +kernel)
theorem phi2182 : Nat.totient 2182 = 1090 := step (p := 2) (m := 1091) (by decide +kernel) (by decide) phi1091 (by decide +kernel)
theorem phi2186 : Nat.totient 2186 = 1092 := step (p := 2) (m := 1093) (by decide +kernel) (by decide) phi1093 (by decide +kernel)
theorem phi2194 : Nat.totient 2194 = 1096 := step (p := 2) (m := 1097) (by decide +kernel) (by decide) phi1097 (by decide +kernel)
theorem phi1099 : Nat.totient 1099 = 936 := step (p := 7) (m := 157) (by decide +kernel) (by decide) phi157 (by decide +kernel)
theorem phi1101 : Nat.totient 1101 = 732 := step (p := 3) (m := 367) (by decide +kernel) (by decide) phi367 (by decide +kernel)
theorem phi2206 : Nat.totient 2206 = 1102 := step (p := 2) (m := 1103) (by decide +kernel) (by decide) phi1103 (by decide +kernel)
end GoldbachEnergy
