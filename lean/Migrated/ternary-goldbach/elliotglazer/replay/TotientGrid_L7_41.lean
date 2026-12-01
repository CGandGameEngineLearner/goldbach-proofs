import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_83
import TotientGrid_L5_66
import TotientGrid_L6_55
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell1160 : Covered 1160 1161 := singleton (i := 1160) (by rw [show 2*1160 = 2320 by decide, phi2320]; decide +kernel)
theorem grid1161x1163 : Covered 1161 1163 := pair cell1161 cell1162
theorem grid1164x1166 : Covered 1164 1166 := pair cell1164 cell1165
end GoldbachEnergy
