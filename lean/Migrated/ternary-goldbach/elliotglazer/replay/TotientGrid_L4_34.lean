import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_18
import TotientGrid_L3_34
import TotientGrid_L3_35
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell473 : Covered 473 474 := singleton (i := 473) (by rw [show 2*473 = 946 by decide, phi946]; decide +kernel)
theorem phi948 : Nat.totient 948 = 312 := step (p := 2) (m := 474) (by decide +kernel) (by decide) phi474 (by decide +kernel)
theorem phi950 : Nat.totient 950 = 360 := step (p := 2) (m := 475) (by decide +kernel) (by decide) phi475 (by decide +kernel)
theorem phi954 : Nat.totient 954 = 312 := step (p := 2) (m := 477) (by decide +kernel) (by decide) phi477 (by decide +kernel)
theorem cell478 : Covered 478 479 := singleton (i := 478) (by rw [show 2*478 = 956 by decide, phi956]; decide +kernel)
theorem cell481 : Covered 481 482 := singleton (i := 481) (by rw [show 2*481 = 962 by decide, phi962]; decide +kernel)
theorem cell482 : Covered 482 483 := singleton (i := 482) (by rw [show 2*482 = 964 by decide, phi964]; decide +kernel)
theorem phi966 : Nat.totient 966 = 264 := step (p := 2) (m := 483) (by decide +kernel) (by decide) phi483 (by decide +kernel)
end GoldbachEnergy
