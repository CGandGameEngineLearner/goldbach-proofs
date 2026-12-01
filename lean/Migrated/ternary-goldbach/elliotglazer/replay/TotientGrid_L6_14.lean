import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_23
import TotientGrid_L3_25
import TotientGrid_L4_23
import TotientGrid_L5_17
import TotientGrid_L5_18
import TotientGrid_L5_19
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell315 : Covered 315 316 := singleton (i := 315) (by rw [show 2*315 = 630 by decide, phi630]; decide +kernel)
theorem grid317x319 : Covered 317 319 := pair cell317 cell318
theorem grid321x323 : Covered 321 323 := pair cell321 cell322
theorem grid325x328 : Covered 325 328 := pair cell325 grid326x328
theorem cell328 : Covered 328 329 := singleton (i := 328) (by rw [show 2*328 = 656 by decide, phi656]; decide +kernel)
theorem cell330 : Covered 330 331 := singleton (i := 330) (by rw [show 2*330 = 660 by decide, phi660]; decide +kernel)
theorem grid332x334 : Covered 332 334 := pair cell332 cell333
theorem grid337x339 : Covered 337 339 := pair cell337 cell338
end GoldbachEnergy
