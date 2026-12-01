import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_75
import TotientGrid_L4_39
import TotientGrid_L4_78
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell1085 : Covered 1085 1086 := singleton (i := 1085) (by rw [show 2*1085 = 2170 by decide, phi2170]; decide +kernel)
theorem cell1086 : Covered 1086 1087 := singleton (i := 1086) (by rw [show 2*1086 = 2172 by decide, phi2172]; decide +kernel)
theorem phi2178 : Nat.totient 2178 = 660 := step (p := 2) (m := 1089) (by decide +kernel) (by decide) phi1089 (by decide +kernel)
theorem cell1090 : Covered 1090 1091 := singleton (i := 1090) (by rw [show 2*1090 = 2180 by decide, phi2180]; decide +kernel)
theorem grid1093x1095 : Covered 1093 1095 := pair cell1093 cell1094
theorem cell1095 : Covered 1095 1096 := singleton (i := 1095) (by rw [show 2*1095 = 2190 by decide, phi2190]; decide +kernel)
theorem phi2192 : Nat.totient 2192 = 1088 := step (p := 2) (m := 1096) (by decide +kernel) (by decide) phi1096 (by decide +kernel)
theorem phi2196 : Nat.totient 2196 = 720 := step (p := 2) (m := 1098) (by decide +kernel) (by decide) phi1098 (by decide +kernel)
end GoldbachEnergy
