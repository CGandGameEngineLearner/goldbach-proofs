import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_20
import TotientGrid_L4_21
import TotientGrid_L5_15
import TotientGrid_L5_16
import TotientGrid_L6_11
import TotientGrid_L6_12
import TotientGrid_L6_13
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell272 : Covered 272 273 := singleton (i := 272) (by rw [show 2*272 = 544 by decide, phi544]; decide +kernel)
theorem grid275x277 : Covered 275 277 := pair cell275 cell276
theorem cell280 : Covered 280 281 := singleton (i := 280) (by rw [show 2*280 = 560 by decide, phi560]; decide +kernel)
theorem grid284x287 : Covered 284 287 := pair cell284 grid285x287
theorem grid289x292 : Covered 289 292 := pair cell289 grid290x292
theorem grid294x296 : Covered 294 296 := pair cell294 cell295
theorem grid296x298 : Covered 296 298 := pair cell296 cell297
theorem cell300 : Covered 300 301 := singleton (i := 300) (by rw [show 2*300 = 600 by decide, phi600]; decide +kernel)
end GoldbachEnergy
