import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_10
import TotientGrid_L4_10
import TotientGrid_L5_10
import TotientGrid_L7_3
import TotientGrid_L7_5
import TotientGrid_L8_2
import TotientGrid_L9_1
import TotientGrid_L9_2
import TotientGrid_L9_3
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid104x109 : Covered 104 109 := pair grid104x106 grid106x109
theorem grid109x118 : Covered 109 118 := pair grid109x113 grid113x118
theorem grid118x127 : Covered 118 127 := pair grid118x122 grid122x127
theorem grid127x129 : Covered 127 129 := pair cell127 cell128
theorem grid143x146 : Covered 143 146 := pair cell143 grid144x146
theorem grid159x164 : Covered 159 164 := pair grid159x161 grid161x164
theorem grid164x173 : Covered 164 173 := pair grid164x168 grid168x173
theorem grid177x182 : Covered 177 182 := pair grid177x179 grid179x182
end GoldbachEnergy
