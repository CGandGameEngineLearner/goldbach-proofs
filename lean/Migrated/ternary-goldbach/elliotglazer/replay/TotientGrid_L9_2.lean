import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_10
import TotientGrid_L4_11
import TotientGrid_L5_6
import TotientGrid_L7_4
import TotientGrid_L8_2
import TotientGrid_L8_3
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid122x127 : Covered 122 127 := pair grid122x124 grid124x127
theorem cell128 : Covered 128 129 := singleton (i := 128) (by rw [show 2*128 = 256 by decide, phi256]; decide +kernel)
theorem grid131x136 : Covered 131 136 := pair grid131x133 grid133x136
theorem grid136x141 : Covered 136 141 := pair grid136x138 grid138x141
theorem grid144x146 : Covered 144 146 := pair cell144 cell145
theorem grid146x155 : Covered 146 155 := pair grid146x150 grid150x155
theorem grid159x161 : Covered 159 161 := pair cell159 cell160
theorem grid161x164 : Covered 161 164 := pair cell161 grid162x164
end GoldbachEnergy
