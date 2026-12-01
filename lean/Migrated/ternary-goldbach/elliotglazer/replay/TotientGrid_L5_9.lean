import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_12
import TotientGrid_L3_13
import TotientGrid_L4_11
import TotientGrid_L4_12
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid157x159 : Covered 157 159 := pair cell157 cell158
theorem cell164 : Covered 164 165 := singleton (i := 164) (by rw [show 2*164 = 328 by decide, phi328]; decide +kernel)
theorem cell165 : Covered 165 166 := singleton (i := 165) (by rw [show 2*165 = 330 by decide, phi330]; decide +kernel)
theorem grid166x168 : Covered 166 168 := pair cell166 cell167
theorem cell170 : Covered 170 171 := singleton (i := 170) (by rw [show 2*170 = 340 by decide, phi340]; decide +kernel)
theorem cell171 : Covered 171 172 := singleton (i := 171) (by rw [show 2*171 = 342 by decide, phi342]; decide +kernel)
theorem cell172 : Covered 172 173 := singleton (i := 172) (by rw [show 2*172 = 344 by decide, phi344]; decide +kernel)
theorem cell174 : Covered 174 175 := singleton (i := 174) (by rw [show 2*174 = 348 by decide, phi348]; decide +kernel)
end GoldbachEnergy
