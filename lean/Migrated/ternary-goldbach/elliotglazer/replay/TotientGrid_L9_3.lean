import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_13
import TotientGrid_L4_14
import TotientGrid_L5_11
import TotientGrid_L6_7
import TotientGrid_L7_5
import TotientGrid_L7_6
import TotientGrid_L8_3
import TotientGrid_L8_4
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid168x173 : Covered 168 173 := pair grid168x170 grid170x173
theorem grid173x177 : Covered 173 177 := pair grid173x175 grid175x177
theorem grid179x182 : Covered 179 182 := pair cell179 grid180x182
theorem grid186x191 : Covered 186 191 := pair grid186x188 grid188x191
theorem cell192 : Covered 192 193 := singleton (i := 192) (by rw [show 2*192 = 384 by decide, phi384]; decide +kernel)
theorem grid195x200 : Covered 195 200 := pair grid195x197 grid197x200
theorem grid200x204 : Covered 200 204 := pair grid200x202 grid202x204
theorem grid206x209 : Covered 206 209 := pair cell206 grid207x209
end GoldbachEnergy
