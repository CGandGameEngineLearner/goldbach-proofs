import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_2
import TotientGrid_L2_3
import TotientGrid_L2_5
import TotientGrid_L2_8
import TotientGrid_L2_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell167 : Covered 167 168 := singleton (i := 167) (by rw [show 2*167 = 334 by decide, phi334]; decide +kernel)
theorem phi338 : Nat.totient 338 = 156 := step (p := 2) (m := 169) (by decide +kernel) (by decide) phi169 (by decide +kernel)
theorem phi171 : Nat.totient 171 = 108 := step (p := 3) (m := 57) (by decide +kernel) (by decide) phi57 (by decide +kernel)
theorem cell173 : Covered 173 174 := singleton (i := 173) (by rw [show 2*173 = 346 by decide, phi346]; decide +kernel)
theorem phi175 : Nat.totient 175 = 120 := step (p := 5) (m := 35) (by decide +kernel) (by decide) phi35 (by decide +kernel)
theorem phi354 : Nat.totient 354 = 116 := step (p := 2) (m := 177) (by decide +kernel) (by decide) phi177 (by decide +kernel)
theorem phi356 : Nat.totient 356 = 176 := step (p := 2) (m := 178) (by decide +kernel) (by decide) phi178 (by decide +kernel)
theorem cell179 : Covered 179 180 := singleton (i := 179) (by rw [show 2*179 = 358 by decide, phi358]; decide +kernel)
end GoldbachEnergy
