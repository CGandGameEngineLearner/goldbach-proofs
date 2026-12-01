import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_41
import TotientGrid_L4_81
import TotientGrid_L4_82
import TotientGrid_L4_83
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1138x1140 : Covered 1138 1140 := pair cell1138 cell1139
theorem cell1143 : Covered 1143 1144 := singleton (i := 1143) (by rw [show 2*1143 = 2286 by decide, phi2286]; decide +kernel)
theorem cell1146 : Covered 1146 1147 := singleton (i := 1146) (by rw [show 2*1146 = 2292 by decide, phi2292]; decide +kernel)
theorem phi2296 : Nat.totient 2296 = 960 := step (p := 2) (m := 1148) (by decide +kernel) (by decide) phi1148 (by decide +kernel)
theorem phi2300 : Nat.totient 2300 = 880 := step (p := 2) (m := 1150) (by decide +kernel) (by decide) phi1150 (by decide +kernel)
theorem phi2310 : Nat.totient 2310 = 480 := step (p := 2) (m := 1155) (by decide +kernel) (by decide) phi1155 (by decide +kernel)
theorem phi2312 : Nat.totient 2312 = 1088 := step (p := 2) (m := 1156) (by decide +kernel) (by decide) phi1156 (by decide +kernel)
theorem cell1158 : Covered 1158 1159 := singleton (i := 1158) (by rw [show 2*1158 = 2316 by decide, phi2316]; decide +kernel)
end GoldbachEnergy
