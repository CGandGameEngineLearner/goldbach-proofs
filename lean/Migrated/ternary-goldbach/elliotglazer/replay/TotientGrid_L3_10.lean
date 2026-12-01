import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_3
import TotientGrid_L2_6
import TotientGrid_L2_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell127 : Covered 127 128 := singleton (i := 127) (by rw [show 2*127 = 254 by decide, phi254]; decide +kernel)
theorem phi258 : Nat.totient 258 = 84 := step (p := 2) (m := 129) (by decide +kernel) (by decide) phi129 (by decide +kernel)
theorem cell131 : Covered 131 132 := singleton (i := 131) (by rw [show 2*131 = 262 by decide, phi262]; decide +kernel)
theorem phi266 : Nat.totient 266 = 108 := step (p := 2) (m := 133) (by decide +kernel) (by decide) phi133 (by decide +kernel)
theorem phi268 : Nat.totient 268 = 132 := step (p := 2) (m := 134) (by decide +kernel) (by decide) phi134 (by decide +kernel)
theorem cell137 : Covered 137 138 := singleton (i := 137) (by rw [show 2*137 = 274 by decide, phi274]; decide +kernel)
theorem cell139 : Covered 139 140 := singleton (i := 139) (by rw [show 2*139 = 278 by decide, phi278]; decide +kernel)
theorem phi282 : Nat.totient 282 = 92 := step (p := 2) (m := 141) (by decide +kernel) (by decide) phi141 (by decide +kernel)
end GoldbachEnergy
