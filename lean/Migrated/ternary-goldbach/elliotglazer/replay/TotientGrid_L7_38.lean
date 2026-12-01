import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_76
import TotientGrid_L4_77
import TotientGrid_L5_62
import TotientGrid_L5_63
import TotientGrid_L6_25
import TotientGrid_L6_51
import TotientGrid_L6_52
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1078x1080 : Covered 1078 1080 := pair cell1078 cell1079
theorem grid1085x1088 : Covered 1085 1088 := pair cell1085 grid1086x1088
theorem cell1092 : Covered 1092 1093 := singleton (i := 1092) (by rw [show 2*1092 = 2184 by decide, phi2184]; decide +kernel)
theorem grid1095x1097 : Covered 1095 1097 := pair cell1095 cell1096
theorem grid1097x1099 : Covered 1097 1099 := pair cell1097 cell1098
theorem cell1100 : Covered 1100 1101 := singleton (i := 1100) (by rw [show 2*1100 = 2200 by decide, phi2200]; decide +kernel)
theorem phi2208 : Nat.totient 2208 = 704 := step (p := 2) (m := 1104) (by decide +kernel) (by decide) phi1104 (by decide +kernel)
theorem grid1106x1108 : Covered 1106 1108 := pair cell1106 cell1107
end GoldbachEnergy
