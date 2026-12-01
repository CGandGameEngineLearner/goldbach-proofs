import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_12
import TotientGrid_L4_13
import TotientGrid_L4_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell175 : Covered 175 176 := singleton (i := 175) (by rw [show 2*175 = 350 by decide, phi350]; decide +kernel)
theorem grid177x179 : Covered 177 179 := pair cell177 cell178
theorem cell182 : Covered 182 183 := singleton (i := 182) (by rw [show 2*182 = 364 by decide, phi364]; decide +kernel)
theorem phi368 : Nat.totient 368 = 176 := step (p := 2) (m := 184) (by decide +kernel) (by decide) phi184 (by decide +kernel)
theorem cell186 : Covered 186 187 := singleton (i := 186) (by rw [show 2*186 = 372 by decide, phi372]; decide +kernel)
theorem cell188 : Covered 188 189 := singleton (i := 188) (by rw [show 2*188 = 376 by decide, phi376]; decide +kernel)
theorem phi378 : Nat.totient 378 = 108 := step (p := 2) (m := 189) (by decide +kernel) (by decide) phi189 (by decide +kernel)
theorem cell190 : Covered 190 191 := singleton (i := 190) (by rw [show 2*190 = 380 by decide, phi380]; decide +kernel)
end GoldbachEnergy
