import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_22
import TotientGrid_L4_23
import TotientGrid_L5_18
import TotientGrid_L6_13
import TotientGrid_L6_14
import TotientGrid_L6_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell304 : Covered 304 305 := singleton (i := 304) (by rw [show 2*304 = 608 by decide, phi608]; decide +kernel)
theorem grid305x307 : Covered 305 307 := pair cell305 cell306
theorem grid308x310 : Covered 308 310 := pair cell308 cell309
theorem cell312 : Covered 312 313 := singleton (i := 312) (by rw [show 2*312 = 624 by decide, phi624]; decide +kernel)
theorem grid314x316 : Covered 314 316 := pair cell314 cell315
theorem grid316x319 : Covered 316 319 := pair cell316 grid317x319
theorem phi648 : Nat.totient 648 = 216 := step (p := 2) (m := 324) (by decide +kernel) (by decide) phi324 (by decide +kernel)
theorem grid328x330 : Covered 328 330 := pair cell328 cell329
end GoldbachEnergy
