import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_13
import TotientGrid_L2_25
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1022 : Nat.totient 1022 = 432 := step (p := 2) (m := 511) (by decide +kernel) (by decide) phi511 (by decide +kernel)
theorem phi1028 : Nat.totient 1028 = 512 := step (p := 2) (m := 514) (by decide +kernel) (by decide) phi514 (by decide +kernel)
theorem phi1030 : Nat.totient 1030 = 408 := step (p := 2) (m := 515) (by decide +kernel) (by decide) phi515 (by decide +kernel)
theorem phi1034 : Nat.totient 1034 = 460 := step (p := 2) (m := 517) (by decide +kernel) (by decide) phi517 (by decide +kernel)
theorem phi1038 : Nat.totient 1038 = 344 := step (p := 2) (m := 519) (by decide +kernel) (by decide) phi519 (by decide +kernel)
theorem cell521 : Covered 521 522 := singleton (i := 521) (by rw [show 2*521 = 1042 by decide, phi1042]; decide +kernel)
theorem cell523 : Covered 523 524 := singleton (i := 523) (by rw [show 2*523 = 1046 by decide, phi1046]; decide +kernel)
theorem phi1052 : Nat.totient 1052 = 524 := step (p := 2) (m := 526) (by decide +kernel) (by decide) phi526 (by decide +kernel)
end GoldbachEnergy
