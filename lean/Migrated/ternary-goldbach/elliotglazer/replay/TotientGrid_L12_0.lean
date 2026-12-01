import Totient
import TotientGrid_L0_0
import TotientGrid_L10_0
import TotientGrid_L10_1
import TotientGrid_L11_0
import TotientGrid_L11_1
import TotientGrid_L1_0
import TotientGrid_L9_0
import TotientGrid_L9_2
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1x37 : Covered 1 37 := pair grid1x19 grid19x37
theorem grid55x73 : Covered 55 73 := pair grid55x64 grid64x73
theorem grid73x91 : Covered 73 91 := pair grid73x82 grid82x91
theorem grid91x109 : Covered 91 109 := pair grid91x100 grid100x109
theorem grid127x136 : Covered 127 136 := pair grid127x131 grid131x136
theorem grid136x146 : Covered 136 146 := pair grid136x141 grid141x146
theorem grid146x164 : Covered 146 164 := pair grid146x155 grid155x164
theorem grid164x182 : Covered 164 182 := pair grid164x173 grid173x182
end GoldbachEnergy
