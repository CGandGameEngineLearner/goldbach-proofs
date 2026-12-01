import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_38
import TotientGrid_L3_39
import TotientGrid_L3_74
import TotientGrid_L3_75
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2150 : Nat.totient 2150 = 840 := step (p := 2) (m := 1075) (by decide +kernel) (by decide) phi1075 (by decide +kernel)
theorem phi2152 : Nat.totient 2152 = 1072 := step (p := 2) (m := 1076) (by decide +kernel) (by decide) phi1076 (by decide +kernel)
theorem cell1077 : Covered 1077 1078 := singleton (i := 1077) (by rw [show 2*1077 = 2154 by decide, phi2154]; decide +kernel)
theorem cell1079 : Covered 1079 1080 := singleton (i := 1079) (by rw [show 2*1079 = 2158 by decide, phi2158]; decide +kernel)
theorem cell1081 : Covered 1081 1082 := singleton (i := 1081) (by rw [show 2*1081 = 2162 by decide, phi2162]; decide +kernel)
theorem cell1082 : Covered 1082 1083 := singleton (i := 1082) (by rw [show 2*1082 = 2164 by decide, phi2164]; decide +kernel)
theorem phi2166 : Nat.totient 2166 = 684 := step (p := 2) (m := 1083) (by decide +kernel) (by decide) phi1083 (by decide +kernel)
theorem phi2168 : Nat.totient 2168 = 1080 := step (p := 2) (m := 1084) (by decide +kernel) (by decide) phi1084 (by decide +kernel)
end GoldbachEnergy
