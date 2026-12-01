import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L6_10
import TotientGrid_L6_9
import TotientGrid_L7_6
import TotientGrid_L7_7
import TotientGrid_L7_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid209x214 : Covered 209 214 := pair grid209x211 grid211x214
theorem cell216 : Covered 216 217 := singleton (i := 216) (by rw [show 2*216 = 432 by decide, phi432]; decide +kernel)
theorem grid219x223 : Covered 219 223 := pair grid219x221 grid221x223
theorem cell224 : Covered 224 225 := singleton (i := 224) (by rw [show 2*224 = 448 by decide, phi448]; decide +kernel)
theorem grid228x232 : Covered 228 232 := pair grid228x230 grid230x232
theorem grid232x237 : Covered 232 237 := pair grid232x234 grid234x237
theorem cell240 : Covered 240 241 := singleton (i := 240) (by rw [show 2*240 = 480 by decide, phi480]; decide +kernel)
theorem grid243x246 : Covered 243 246 := pair cell243 grid244x246
end GoldbachEnergy
