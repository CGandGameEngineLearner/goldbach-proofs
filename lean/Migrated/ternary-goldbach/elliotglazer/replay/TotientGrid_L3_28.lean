import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_10
import TotientGrid_L2_19
import TotientGrid_L2_4
import TotientGrid_L2_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi764 : Nat.totient 764 = 380 := step (p := 2) (m := 382) (by decide +kernel) (by decide) phi382 (by decide +kernel)
theorem cell383 : Covered 383 384 := singleton (i := 383) (by rw [show 2*383 = 766 by decide, phi766]; decide +kernel)
theorem phi385 : Nat.totient 385 = 240 := step (p := 5) (m := 77) (by decide +kernel) (by decide) phi77 (by decide +kernel)
theorem phi772 : Nat.totient 772 = 384 := step (p := 2) (m := 386) (by decide +kernel) (by decide) phi386 (by decide +kernel)
theorem phi387 : Nat.totient 387 = 252 := step (p := 3) (m := 129) (by decide +kernel) (by decide) phi129 (by decide +kernel)
theorem cell389 : Covered 389 390 := singleton (i := 389) (by rw [show 2*389 = 778 by decide, phi778]; decide +kernel)
theorem phi782 : Nat.totient 782 = 352 := step (p := 2) (m := 391) (by decide +kernel) (by decide) phi391 (by decide +kernel)
theorem phi786 : Nat.totient 786 = 260 := step (p := 2) (m := 393) (by decide +kernel) (by decide) phi393 (by decide +kernel)
end GoldbachEnergy
