import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_10
import TotientGrid_L4_11
import TotientGrid_L4_21
import TotientGrid_L4_22
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi588 : Nat.totient 588 = 168 := step (p := 2) (m := 294) (by decide +kernel) (by decide) phi294 (by decide +kernel)
theorem phi592 : Nat.totient 592 = 288 := step (p := 2) (m := 296) (by decide +kernel) (by decide) phi296 (by decide +kernel)
theorem phi594 : Nat.totient 594 = 180 := step (p := 2) (m := 297) (by decide +kernel) (by decide) phi297 (by decide +kernel)
theorem grid301x303 : Covered 301 303 := pair cell301 cell302
theorem phi612 : Nat.totient 612 = 192 := step (p := 2) (m := 306) (by decide +kernel) (by decide) phi306 (by decide +kernel)
theorem phi616 : Nat.totient 616 = 240 := step (p := 2) (m := 308) (by decide +kernel) (by decide) phi308 (by decide +kernel)
theorem cell310 : Covered 310 311 := singleton (i := 310) (by rw [show 2*310 = 620 by decide, phi620]; decide +kernel)
theorem phi630 : Nat.totient 630 = 144 := step (p := 2) (m := 315) (by decide +kernel) (by decide) phi315 (by decide +kernel)
end GoldbachEnergy
