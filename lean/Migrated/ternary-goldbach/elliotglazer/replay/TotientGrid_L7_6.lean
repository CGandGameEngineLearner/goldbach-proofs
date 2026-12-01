import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_15
import TotientGrid_L4_13
import TotientGrid_L4_14
import TotientGrid_L4_15
import TotientGrid_L5_10
import TotientGrid_L5_11
import TotientGrid_L6_7
import TotientGrid_L6_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid184x186 : Covered 184 186 := pair cell184 cell185
theorem grid189x191 : Covered 189 191 := pair cell189 cell190
theorem grid195x197 : Covered 195 197 := pair cell195 cell196
theorem grid198x200 : Covered 198 200 := pair cell198 cell199
theorem cell200 : Covered 200 201 := singleton (i := 200) (by rw [show 2*200 = 400 by decide, phi400]; decide +kernel)
theorem grid204x206 : Covered 204 206 := pair cell204 cell205
theorem cell208 : Covered 208 209 := singleton (i := 208) (by rw [show 2*208 = 416 by decide, phi416]; decide +kernel)
theorem grid209x211 : Covered 209 211 := pair cell209 cell210
end GoldbachEnergy
