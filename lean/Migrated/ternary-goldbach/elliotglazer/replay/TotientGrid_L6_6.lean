import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_11
import TotientGrid_L4_10
import TotientGrid_L5_4
import TotientGrid_L5_8
import TotientGrid_L5_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid146x148 : Covered 146 148 := pair cell146 cell147
theorem grid148x150 : Covered 148 150 := pair cell148 cell149
theorem cell150 : Covered 150 151 := singleton (i := 150) (by rw [show 2*150 = 300 by decide, phi300]; decide +kernel)
theorem cell152 : Covered 152 153 := singleton (i := 152) (by rw [show 2*152 = 304 by decide, phi304]; decide +kernel)
theorem grid153x155 : Covered 153 155 := pair cell153 cell154
theorem cell156 : Covered 156 157 := singleton (i := 156) (by rw [show 2*156 = 312 by decide, phi312]; decide +kernel)
theorem phi324 : Nat.totient 324 = 108 := step (p := 2) (m := 162) (by decide +kernel) (by decide) phi162 (by decide +kernel)
theorem grid164x166 : Covered 164 166 := pair cell164 cell165
end GoldbachEnergy
