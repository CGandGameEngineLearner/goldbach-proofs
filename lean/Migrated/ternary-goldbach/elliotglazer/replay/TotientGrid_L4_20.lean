import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_10
import TotientGrid_L3_11
import TotientGrid_L3_21
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi564 : Nat.totient 564 = 184 := step (p := 2) (m := 282) (by decide +kernel) (by decide) phi282 (by decide +kernel)
theorem phi568 : Nat.totient 568 = 280 := step (p := 2) (m := 284) (by decide +kernel) (by decide) phi284 (by decide +kernel)
theorem phi570 : Nat.totient 570 = 144 := step (p := 2) (m := 285) (by decide +kernel) (by decide) phi285 (by decide +kernel)
theorem phi572 : Nat.totient 572 = 240 := step (p := 2) (m := 286) (by decide +kernel) (by decide) phi286 (by decide +kernel)
theorem cell287 : Covered 287 288 := singleton (i := 287) (by rw [show 2*287 = 574 by decide, phi574]; decide +kernel)
theorem cell289 : Covered 289 290 := singleton (i := 289) (by rw [show 2*289 = 578 by decide, phi578]; decide +kernel)
theorem phi580 : Nat.totient 580 = 224 := step (p := 2) (m := 290) (by decide +kernel) (by decide) phi290 (by decide +kernel)
theorem cell291 : Covered 291 292 := singleton (i := 291) (by rw [show 2*291 = 582 by decide, phi582]; decide +kernel)
end GoldbachEnergy
