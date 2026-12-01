import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_18
import TotientGrid_L2_19
import TotientGrid_L2_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi730 : Nat.totient 730 = 288 := step (p := 2) (m := 365) (by decide +kernel) (by decide) phi365 (by decide +kernel)
theorem cell367 : Covered 367 368 := singleton (i := 367) (by rw [show 2*367 = 734 by decide, phi734]; decide +kernel)
theorem phi369 : Nat.totient 369 = 240 := step (p := 3) (m := 123) (by decide +kernel) (by decide) phi123 (by decide +kernel)
theorem phi742 : Nat.totient 742 = 312 := step (p := 2) (m := 371) (by decide +kernel) (by decide) phi371 (by decide +kernel)
theorem cell373 : Covered 373 374 := singleton (i := 373) (by rw [show 2*373 = 746 by decide, phi746]; decide +kernel)
theorem phi754 : Nat.totient 754 = 336 := step (p := 2) (m := 377) (by decide +kernel) (by decide) phi377 (by decide +kernel)
theorem cell379 : Covered 379 380 := singleton (i := 379) (by rw [show 2*379 = 758 by decide, phi758]; decide +kernel)
theorem phi762 : Nat.totient 762 = 252 := step (p := 2) (m := 381) (by decide +kernel) (by decide) phi381 (by decide +kernel)
end GoldbachEnergy
