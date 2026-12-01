import Totient
import TotientGrid_L0_0
import TotientGrid_L10_2
import TotientGrid_L11_0
import TotientGrid_L11_2
import TotientGrid_L12_0
import TotientGrid_L12_1
import TotientGrid_L1_0
import TotientGrid_L8_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid37x73 : Covered 37 73 := pair grid37x55 grid55x73
theorem grid73x109 : Covered 73 109 := pair grid73x91 grid91x109
theorem grid127x146 : Covered 127 146 := pair grid127x136 grid136x146
theorem grid146x182 : Covered 146 182 := pair grid146x164 grid164x182
theorem grid182x200 : Covered 182 200 := pair grid182x191 grid191x200
theorem grid219x255 : Covered 219 255 := pair grid219x237 grid237x255
theorem grid255x264 : Covered 255 264 := pair grid255x259 grid259x264
theorem grid273x292 : Covered 273 292 := pair grid273x282 grid282x292
end GoldbachEnergy
