import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_79
import TotientGrid_L4_80
import TotientGrid_L5_32
import TotientGrid_L5_63
import TotientGrid_L5_64
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell1110 : Covered 1110 1111 := singleton (i := 1110) (by rw [show 2*1110 = 2220 by decide, phi2220]; decide +kernel)
theorem cell1112 : Covered 1112 1113 := singleton (i := 1112) (by rw [show 2*1112 = 2224 by decide, phi2224]; decide +kernel)
theorem grid1113x1115 : Covered 1113 1115 := pair cell1113 cell1114
theorem phi2232 : Nat.totient 2232 = 720 := step (p := 2) (m := 1116) (by decide +kernel) (by decide) phi1116 (by decide +kernel)
theorem grid1118x1120 : Covered 1118 1120 := pair cell1118 cell1119
theorem cell1122 : Covered 1122 1123 := singleton (i := 1122) (by rw [show 2*1122 = 2244 by decide, phi2244]; decide +kernel)
theorem phi2250 : Nat.totient 2250 = 600 := step (p := 2) (m := 1125) (by decide +kernel) (by decide) phi1125 (by decide +kernel)
theorem phi2256 : Nat.totient 2256 = 736 := step (p := 2) (m := 1128) (by decide +kernel) (by decide) phi1128 (by decide +kernel)
end GoldbachEnergy
