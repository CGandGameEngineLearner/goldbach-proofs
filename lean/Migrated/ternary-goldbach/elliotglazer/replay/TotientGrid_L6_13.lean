import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_23
import TotientGrid_L5_17
import TotientGrid_L5_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell296 : Covered 296 297 := singleton (i := 296) (by rw [show 2*296 = 592 by decide, phi592]; decide +kernel)
theorem cell297 : Covered 297 298 := singleton (i := 297) (by rw [show 2*297 = 594 by decide, phi594]; decide +kernel)
theorem phi600 : Nat.totient 600 = 160 := step (p := 2) (m := 300) (by decide +kernel) (by decide) phi300 (by decide +kernel)
theorem phi608 : Nat.totient 608 = 288 := step (p := 2) (m := 304) (by decide +kernel) (by decide) phi304 (by decide +kernel)
theorem cell306 : Covered 306 307 := singleton (i := 306) (by rw [show 2*306 = 612 by decide, phi612]; decide +kernel)
theorem cell308 : Covered 308 309 := singleton (i := 308) (by rw [show 2*308 = 616 by decide, phi616]; decide +kernel)
theorem grid310x312 : Covered 310 312 := pair cell310 cell311
theorem phi624 : Nat.totient 624 = 192 := step (p := 2) (m := 312) (by decide +kernel) (by decide) phi312 (by decide +kernel)
end GoldbachEnergy
