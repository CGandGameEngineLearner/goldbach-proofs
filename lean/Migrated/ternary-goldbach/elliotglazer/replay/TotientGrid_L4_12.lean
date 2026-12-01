import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_13
import TotientGrid_L3_6
import TotientGrid_L3_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell169 : Covered 169 170 := singleton (i := 169) (by rw [show 2*169 = 338 by decide, phi338]; decide +kernel)
theorem phi340 : Nat.totient 340 = 128 := step (p := 2) (m := 170) (by decide +kernel) (by decide) phi170 (by decide +kernel)
theorem phi342 : Nat.totient 342 = 108 := step (p := 2) (m := 171) (by decide +kernel) (by decide) phi171 (by decide +kernel)
theorem phi344 : Nat.totient 344 = 168 := step (p := 2) (m := 172) (by decide +kernel) (by decide) phi172 (by decide +kernel)
theorem phi348 : Nat.totient 348 = 112 := step (p := 2) (m := 174) (by decide +kernel) (by decide) phi174 (by decide +kernel)
theorem phi350 : Nat.totient 350 = 120 := step (p := 2) (m := 175) (by decide +kernel) (by decide) phi175 (by decide +kernel)
theorem cell177 : Covered 177 178 := singleton (i := 177) (by rw [show 2*177 = 354 by decide, phi354]; decide +kernel)
theorem cell178 : Covered 178 179 := singleton (i := 178) (by rw [show 2*178 = 356 by decide, phi356]; decide +kernel)
end GoldbachEnergy
