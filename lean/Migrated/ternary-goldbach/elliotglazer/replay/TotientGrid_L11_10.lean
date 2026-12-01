import Totient
import TotientGrid_L0_0
import TotientGrid_L10_15
import TotientGrid_L10_16
import TotientGrid_L1_0
import TotientGrid_L7_39
import TotientGrid_L9_22
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1129x1138 : Covered 1129 1138 := pair grid1129x1133 grid1133x1138
theorem cell1152 : Covered 1152 1153 := singleton (i := 1152) (by rw [show 2*1152 = 2304 by decide, phi2304]; decide +kernel)
theorem grid1156x1166 : Covered 1156 1166 := pair grid1156x1161 grid1161x1166
end GoldbachEnergy
