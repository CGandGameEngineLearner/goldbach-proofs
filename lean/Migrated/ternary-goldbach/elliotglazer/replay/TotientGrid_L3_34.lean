import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_12
import TotientGrid_L2_22
import TotientGrid_L2_23
import TotientGrid_L2_5
import TotientGrid_L2_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell467 : Covered 467 468 := singleton (i := 467) (by rw [show 2*467 = 934 by decide, phi934]; decide +kernel)
theorem phi938 : Nat.totient 938 = 396 := step (p := 2) (m := 469) (by decide +kernel) (by decide) phi469 (by decide +kernel)
theorem phi942 : Nat.totient 942 = 312 := step (p := 2) (m := 471) (by decide +kernel) (by decide) phi471 (by decide +kernel)
theorem phi946 : Nat.totient 946 = 420 := step (p := 2) (m := 473) (by decide +kernel) (by decide) phi473 (by decide +kernel)
theorem phi475 : Nat.totient 475 = 360 := step (p := 5) (m := 95) (by decide +kernel) (by decide) phi95 (by decide +kernel)
theorem phi477 : Nat.totient 477 = 312 := step (p := 3) (m := 159) (by decide +kernel) (by decide) phi159 (by decide +kernel)
theorem phi956 : Nat.totient 956 = 476 := step (p := 2) (m := 478) (by decide +kernel) (by decide) phi478 (by decide +kernel)
theorem cell479 : Covered 479 480 := singleton (i := 479) (by rw [show 2*479 = 958 by decide, phi958]; decide +kernel)
end GoldbachEnergy
