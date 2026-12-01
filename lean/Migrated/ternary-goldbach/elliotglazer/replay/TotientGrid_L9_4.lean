import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_17
import TotientGrid_L3_18
import TotientGrid_L5_12
import TotientGrid_L6_10
import TotientGrid_L6_11
import TotientGrid_L7_8
import TotientGrid_L8_2
import TotientGrid_L8_5
import TotientGrid_L8_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid216x219 : Covered 216 219 := pair cell216 grid217x219
theorem grid223x225 : Covered 223 225 := pair cell223 cell224
theorem grid228x237 : Covered 228 237 := pair grid228x232 grid232x237
theorem grid239x241 : Covered 239 241 := pair cell239 cell240
theorem grid241x246 : Covered 241 246 := pair grid241x243 grid243x246
theorem grid250x255 : Covered 250 255 := pair grid250x252 grid252x255
theorem phi512 : Nat.totient 512 = 256 := step (p := 2) (m := 256) (by decide +kernel) (by decide) phi256 (by decide +kernel)
theorem grid264x268 : Covered 264 268 := pair grid264x266 grid266x268
end GoldbachEnergy
