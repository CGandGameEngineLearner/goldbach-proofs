import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_11
import TotientGrid_L5_9
import TotientGrid_L6_3
import TotientGrid_L6_6
import TotientGrid_L6_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid155x157 : Covered 155 157 := pair cell155 cell156
theorem phi320 : Nat.totient 320 = 128 := step (p := 2) (m := 160) (by decide +kernel) (by decide) phi160 (by decide +kernel)
theorem cell162 : Covered 162 163 := singleton (i := 162) (by rw [show 2*162 = 324 by decide, phi324]; decide +kernel)
theorem grid164x168 : Covered 164 168 := pair grid164x166 grid166x168
theorem cell168 : Covered 168 169 := singleton (i := 168) (by rw [show 2*168 = 336 by decide, phi336]; decide +kernel)
theorem grid170x173 : Covered 170 173 := pair cell170 grid171x173
theorem cell176 : Covered 176 177 := singleton (i := 176) (by rw [show 2*176 = 352 by decide, phi352]; decide +kernel)
theorem cell180 : Covered 180 181 := singleton (i := 180) (by rw [show 2*180 = 360 by decide, phi360]; decide +kernel)
end GoldbachEnergy
