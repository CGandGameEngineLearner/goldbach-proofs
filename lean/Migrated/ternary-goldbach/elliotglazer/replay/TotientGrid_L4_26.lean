import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_14
import TotientGrid_L3_26
import TotientGrid_L3_27
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell362 : Covered 362 363 := singleton (i := 362) (by rw [show 2*362 = 724 by decide, phi724]; decide +kernel)
theorem phi726 : Nat.totient 726 = 220 := step (p := 2) (m := 363) (by decide +kernel) (by decide) phi363 (by decide +kernel)
theorem cell365 : Covered 365 366 := singleton (i := 365) (by rw [show 2*365 = 730 by decide, phi730]; decide +kernel)
theorem phi732 : Nat.totient 732 = 240 := step (p := 2) (m := 366) (by decide +kernel) (by decide) phi366 (by decide +kernel)
theorem phi738 : Nat.totient 738 = 240 := step (p := 2) (m := 369) (by decide +kernel) (by decide) phi369 (by decide +kernel)
theorem phi740 : Nat.totient 740 = 288 := step (p := 2) (m := 370) (by decide +kernel) (by decide) phi370 (by decide +kernel)
theorem cell371 : Covered 371 372 := singleton (i := 371) (by rw [show 2*371 = 742 by decide, phi742]; decide +kernel)
theorem phi748 : Nat.totient 748 = 320 := step (p := 2) (m := 374) (by decide +kernel) (by decide) phi374 (by decide +kernel)
end GoldbachEnergy
