import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L5_19
import TotientGrid_L6_14
import TotientGrid_L7_10
import TotientGrid_L7_11
import TotientGrid_L7_12
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell324 : Covered 324 325 := singleton (i := 324) (by rw [show 2*324 = 648 by decide, phi648]; decide +kernel)
theorem grid328x332 : Covered 328 332 := pair grid328x330 grid330x332
theorem cell336 : Covered 336 337 := singleton (i := 336) (by rw [show 2*336 = 672 by decide, phi672]; decide +kernel)
theorem grid337x341 : Covered 337 341 := pair grid337x339 grid339x341
theorem grid343x346 : Covered 343 346 := pair cell343 grid344x346
theorem grid346x350 : Covered 346 350 := pair grid346x348 grid348x350
theorem cell352 : Covered 352 353 := singleton (i := 352) (by rw [show 2*352 = 704 by decide, phi704]; decide +kernel)
theorem cell360 : Covered 360 361 := singleton (i := 360) (by rw [show 2*360 = 720 by decide, phi720]; decide +kernel)
end GoldbachEnergy
