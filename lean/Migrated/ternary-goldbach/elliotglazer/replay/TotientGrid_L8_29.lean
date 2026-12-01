import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_75
import TotientGrid_L4_78
import TotientGrid_L5_62
import TotientGrid_L5_63
import TotientGrid_L6_51
import TotientGrid_L6_53
import TotientGrid_L7_18
import TotientGrid_L7_38
import TotientGrid_L7_39
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1083x1088 : Covered 1083 1088 := pair grid1083x1085 grid1085x1088
theorem phi2176 : Nat.totient 2176 = 1024 := step (p := 2) (m := 1088) (by decide +kernel) (by decide) phi1088 (by decide +kernel)
theorem grid1091x1093 : Covered 1091 1093 := pair cell1091 cell1092
theorem grid1093x1097 : Covered 1093 1097 := pair grid1093x1095 grid1095x1097
theorem grid1100x1102 : Covered 1100 1102 := pair cell1100 cell1101
theorem cell1104 : Covered 1104 1105 := singleton (i := 1104) (by rw [show 2*1104 = 2208 by decide, phi2208]; decide +kernel)
theorem grid1108x1111 : Covered 1108 1111 := pair cell1108 grid1109x1111
theorem grid1111x1115 : Covered 1111 1115 := pair grid1111x1113 grid1113x1115
end GoldbachEnergy
