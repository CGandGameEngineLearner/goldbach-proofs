import Totient
import TotientGrid_L0_0
import TotientGrid_L10_1
import TotientGrid_L10_2
import TotientGrid_L1_0
import TotientGrid_L5_11
import TotientGrid_L5_8
import TotientGrid_L8_3
import TotientGrid_L8_5
import TotientGrid_L9_3
import TotientGrid_L9_4
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid141x146 : Covered 141 146 := pair grid141x143 grid143x146
theorem grid155x164 : Covered 155 164 := pair grid155x159 grid159x164
theorem grid173x182 : Covered 173 182 := pair grid173x177 grid177x182
theorem grid191x195 : Covered 191 195 := pair grid191x193 grid193x195
theorem grid200x209 : Covered 200 209 := pair grid200x204 grid204x209
theorem grid209x219 : Covered 209 219 := pair grid209x214 grid214x219
theorem grid219x228 : Covered 219 228 := pair grid219x223 grid223x228
theorem grid237x246 : Covered 237 246 := pair grid237x241 grid241x246
end GoldbachEnergy
