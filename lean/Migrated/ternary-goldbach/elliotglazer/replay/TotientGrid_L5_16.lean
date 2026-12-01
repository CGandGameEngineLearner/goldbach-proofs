import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_20
import TotientGrid_L4_19
import TotientGrid_L4_20
import TotientGrid_L4_21
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid277x279 : Covered 277 279 := pair cell277 cell278
theorem cell279 : Covered 279 280 := singleton (i := 279) (by rw [show 2*279 = 558 by decide, phi558]; decide +kernel)
theorem cell282 : Covered 282 283 := singleton (i := 282) (by rw [show 2*282 = 564 by decide, phi564]; decide +kernel)
theorem cell284 : Covered 284 285 := singleton (i := 284) (by rw [show 2*284 = 568 by decide, phi568]; decide +kernel)
theorem cell285 : Covered 285 286 := singleton (i := 285) (by rw [show 2*285 = 570 by decide, phi570]; decide +kernel)
theorem cell286 : Covered 286 287 := singleton (i := 286) (by rw [show 2*286 = 572 by decide, phi572]; decide +kernel)
theorem cell290 : Covered 290 291 := singleton (i := 290) (by rw [show 2*290 = 580 by decide, phi580]; decide +kernel)
theorem cell292 : Covered 292 293 := singleton (i := 292) (by rw [show 2*292 = 584 by decide, phi584]; decide +kernel)
end GoldbachEnergy
