import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_13
import TotientGrid_L3_19
import TotientGrid_L3_37
import TotientGrid_L3_38
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell515 : Covered 515 516 := singleton (i := 515) (by rw [show 2*515 = 1030 by decide, phi1030]; decide +kernel)
theorem cell517 : Covered 517 518 := singleton (i := 517) (by rw [show 2*517 = 1034 by decide, phi1034]; decide +kernel)
theorem phi1036 : Nat.totient 1036 = 432 := step (p := 2) (m := 518) (by decide +kernel) (by decide) phi518 (by decide +kernel)
theorem cell519 : Covered 519 520 := singleton (i := 519) (by rw [show 2*519 = 1038 by decide, phi1038]; decide +kernel)
theorem phi1048 : Nat.totient 1048 = 520 := step (p := 2) (m := 524) (by decide +kernel) (by decide) phi524 (by decide +kernel)
theorem phi525 : Nat.totient 525 = 240 := step (p := 3) (m := 175) (by decide +kernel) (by decide) phi175 (by decide +kernel)
theorem cell526 : Covered 526 527 := singleton (i := 526) (by rw [show 2*526 = 1052 by decide, phi1052]; decide +kernel)
theorem cell527 : Covered 527 528 := singleton (i := 527) (by rw [show 2*527 = 1054 by decide, phi1054]; decide +kernel)
end GoldbachEnergy
