import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L5_33
import TotientGrid_L5_65
import TotientGrid_L5_66
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell1150 : Covered 1150 1151 := singleton (i := 1150) (by rw [show 2*1150 = 2300 by decide, phi2300]; decide +kernel)
theorem cell1155 : Covered 1155 1156 := singleton (i := 1155) (by rw [show 2*1155 = 2310 by decide, phi2310]; decide +kernel)
theorem cell1156 : Covered 1156 1157 := singleton (i := 1156) (by rw [show 2*1156 = 2312 by decide, phi2312]; decide +kernel)
theorem phi2320 : Nat.totient 2320 = 896 := step (p := 2) (m := 1160) (by decide +kernel) (by decide) phi1160 (by decide +kernel)
theorem cell1161 : Covered 1161 1162 := singleton (i := 1161) (by rw [show 2*1161 = 2322 by decide, phi2322]; decide +kernel)
theorem cell1164 : Covered 1164 1165 := singleton (i := 1164) (by rw [show 2*1164 = 2328 by decide, phi2328]; decide +kernel)
end GoldbachEnergy
