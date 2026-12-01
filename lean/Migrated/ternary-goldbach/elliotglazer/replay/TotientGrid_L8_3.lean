import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_12
import TotientGrid_L4_12
import TotientGrid_L4_9
import TotientGrid_L5_7
import TotientGrid_L5_9
import TotientGrid_L7_4
import TotientGrid_L7_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid133x136 : Covered 133 136 := pair cell133 grid134x136
theorem grid138x141 : Covered 138 141 := pair cell138 grid139x141
theorem cell144 : Covered 144 145 := singleton (i := 144) (by rw [show 2*144 = 288 by decide, phi288]; decide +kernel)
theorem grid150x155 : Covered 150 155 := pair grid150x152 grid152x155
theorem grid155x159 : Covered 155 159 := pair grid155x157 grid157x159
theorem cell160 : Covered 160 161 := singleton (i := 160) (by rw [show 2*160 = 320 by decide, phi320]; decide +kernel)
theorem grid162x164 : Covered 162 164 := pair cell162 cell163
theorem grid168x170 : Covered 168 170 := pair cell168 cell169
end GoldbachEnergy
