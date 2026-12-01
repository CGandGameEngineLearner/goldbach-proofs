import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_11
import TotientGrid_L2_18
import TotientGrid_L2_26
import TotientGrid_L2_49
import TotientGrid_L2_50
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2158 : Nat.totient 2158 = 984 := step (p := 2) (m := 1079) (by decide +kernel) (by decide) phi1079 (by decide +kernel)
theorem phi2162 : Nat.totient 2162 = 1012 := step (p := 2) (m := 1081) (by decide +kernel) (by decide) phi1081 (by decide +kernel)
theorem phi2164 : Nat.totient 2164 = 1080 := step (p := 2) (m := 1082) (by decide +kernel) (by decide) phi1082 (by decide +kernel)
theorem phi1083 : Nat.totient 1083 = 684 := step (p := 3) (m := 361) (by decide +kernel) (by decide) phi361 (by decide +kernel)
theorem phi1085 : Nat.totient 1085 = 720 := step (p := 5) (m := 217) (by decide +kernel) (by decide) phi217 (by decide +kernel)
theorem cell1087 : Covered 1087 1088 := singleton (i := 1087) (by rw [show 2*1087 = 2174 by decide, phi2174]; decide +kernel)
theorem cell1091 : Covered 1091 1092 := singleton (i := 1091) (by rw [show 2*1091 = 2182 by decide, phi2182]; decide +kernel)
theorem cell1093 : Covered 1093 1094 := singleton (i := 1093) (by rw [show 2*1093 = 2186 by decide, phi2186]; decide +kernel)
end GoldbachEnergy
