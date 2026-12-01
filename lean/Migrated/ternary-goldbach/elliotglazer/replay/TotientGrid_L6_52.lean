import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_75
import TotientGrid_L3_76
import TotientGrid_L5_31
import TotientGrid_L5_62
import TotientGrid_L5_63
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1086x1088 : Covered 1086 1088 := pair cell1086 cell1087
theorem cell1089 : Covered 1089 1090 := singleton (i := 1089) (by rw [show 2*1089 = 2178 by decide, phi2178]; decide +kernel)
theorem phi2184 : Nat.totient 2184 = 576 := step (p := 2) (m := 1092) (by decide +kernel) (by decide) phi1092 (by decide +kernel)
theorem cell1096 : Covered 1096 1097 := singleton (i := 1096) (by rw [show 2*1096 = 2192 by decide, phi2192]; decide +kernel)
theorem cell1098 : Covered 1098 1099 := singleton (i := 1098) (by rw [show 2*1098 = 2196 by decide, phi2196]; decide +kernel)
theorem phi2200 : Nat.totient 2200 = 800 := step (p := 2) (m := 1100) (by decide +kernel) (by decide) phi1100 (by decide +kernel)
theorem grid1102x1104 : Covered 1102 1104 := pair cell1102 cell1103
theorem cell1107 : Covered 1107 1108 := singleton (i := 1107) (by rw [show 2*1107 = 2214 by decide, phi2214]; decide +kernel)
end GoldbachEnergy
