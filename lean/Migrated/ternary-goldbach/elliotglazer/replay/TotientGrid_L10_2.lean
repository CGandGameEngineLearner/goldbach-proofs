import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_14
import TotientGrid_L5_12
import TotientGrid_L6_10
import TotientGrid_L7_6
import TotientGrid_L7_7
import TotientGrid_L8_4
import TotientGrid_L8_6
import TotientGrid_L9_3
import TotientGrid_L9_4
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid182x191 : Covered 182 191 := pair grid182x186 grid186x191
theorem grid191x193 : Covered 191 193 := pair cell191 cell192
theorem grid204x209 : Covered 204 209 := pair grid204x206 grid206x209
theorem grid214x219 : Covered 214 219 := pair grid214x216 grid216x219
theorem grid223x228 : Covered 223 228 := pair grid223x225 grid225x228
theorem grid237x241 : Covered 237 241 := pair grid237x239 grid239x241
theorem grid246x255 : Covered 246 255 := pair grid246x250 grid250x255
theorem cell256 : Covered 256 257 := singleton (i := 256) (by rw [show 2*256 = 512 by decide, phi512]; decide +kernel)
end GoldbachEnergy
