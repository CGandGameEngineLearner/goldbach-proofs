import Totient
import TotientGrid_L0_0
import TotientGrid_L10_2
import TotientGrid_L10_3
import TotientGrid_L11_1
import TotientGrid_L11_2
import TotientGrid_L1_0
import TotientGrid_L6_11
import TotientGrid_L8_6
import TotientGrid_L9_3
import TotientGrid_L9_4
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid191x200 : Covered 191 200 := pair grid191x195 grid195x200
theorem grid200x219 : Covered 200 219 := pair grid200x209 grid209x219
theorem grid219x237 : Covered 219 237 := pair grid219x228 grid228x237
theorem grid237x255 : Covered 237 255 := pair grid237x246 grid246x255
theorem grid255x259 : Covered 255 259 := pair grid255x257 grid257x259
theorem grid282x292 : Covered 282 292 := pair grid282x287 grid287x292
theorem grid292x310 : Covered 292 310 := pair grid292x301 grid301x310
theorem grid319x328 : Covered 319 328 := pair grid319x323 grid323x328
end GoldbachEnergy
