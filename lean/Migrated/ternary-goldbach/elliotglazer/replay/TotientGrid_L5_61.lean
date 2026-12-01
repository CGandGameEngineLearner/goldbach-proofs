import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_39
import TotientGrid_L4_76
import TotientGrid_L4_77
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2142 : Nat.totient 2142 = 576 := step (p := 2) (m := 1071) (by decide +kernel) (by decide) phi1071 (by decide +kernel)
theorem cell1074 : Covered 1074 1075 := singleton (i := 1074) (by rw [show 2*1074 = 2148 by decide, phi2148]; decide +kernel)
theorem cell1075 : Covered 1075 1076 := singleton (i := 1075) (by rw [show 2*1075 = 2150 by decide, phi2150]; decide +kernel)
theorem cell1076 : Covered 1076 1077 := singleton (i := 1076) (by rw [show 2*1076 = 2152 by decide, phi2152]; decide +kernel)
theorem phi2156 : Nat.totient 2156 = 840 := step (p := 2) (m := 1078) (by decide +kernel) (by decide) phi1078 (by decide +kernel)
theorem grid1081x1083 : Covered 1081 1083 := pair cell1081 cell1082
theorem cell1083 : Covered 1083 1084 := singleton (i := 1083) (by rw [show 2*1083 = 2166 by decide, phi2166]; decide +kernel)
theorem cell1084 : Covered 1084 1085 := singleton (i := 1084) (by rw [show 2*1084 = 2168 by decide, phi2168]; decide +kernel)
end GoldbachEnergy
