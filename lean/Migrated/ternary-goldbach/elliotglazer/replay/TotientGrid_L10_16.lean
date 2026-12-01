import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L7_40
import TotientGrid_L9_10
import TotientGrid_L9_22
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2304 : Nat.totient 2304 = 768 := step (p := 2) (m := 1152) (by decide +kernel) (by decide) phi1152 (by decide +kernel)
theorem grid1156x1161 : Covered 1156 1161 := pair grid1156x1158 grid1158x1161
end GoldbachEnergy
