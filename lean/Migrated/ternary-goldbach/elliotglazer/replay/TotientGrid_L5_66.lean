import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_41
import TotientGrid_L4_83
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2322 : Nat.totient 2322 = 756 := step (p := 2) (m := 1161) (by decide +kernel) (by decide) phi1161 (by decide +kernel)
theorem cell1162 : Covered 1162 1163 := singleton (i := 1162) (by rw [show 2*1162 = 2324 by decide, phi2324]; decide +kernel)
theorem phi2328 : Nat.totient 2328 = 768 := step (p := 2) (m := 1164) (by decide +kernel) (by decide) phi1164 (by decide +kernel)
end GoldbachEnergy
