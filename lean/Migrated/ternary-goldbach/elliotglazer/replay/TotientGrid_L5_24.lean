import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_15
import TotientGrid_L4_30
import TotientGrid_L4_31
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi848 : Nat.totient 848 = 416 := step (p := 2) (m := 424) (by decide +kernel) (by decide) phi424 (by decide +kernel)
theorem cell425 : Covered 425 426 := singleton (i := 425) (by rw [show 2*425 = 850 by decide, phi850]; decide +kernel)
theorem cell426 : Covered 426 427 := singleton (i := 426) (by rw [show 2*426 = 852 by decide, phi852]; decide +kernel)
theorem cell428 : Covered 428 429 := singleton (i := 428) (by rw [show 2*428 = 856 by decide, phi856]; decide +kernel)
theorem cell429 : Covered 429 430 := singleton (i := 429) (by rw [show 2*429 = 858 by decide, phi858]; decide +kernel)
theorem cell430 : Covered 430 431 := singleton (i := 430) (by rw [show 2*430 = 860 by decide, phi860]; decide +kernel)
theorem cell434 : Covered 434 435 := singleton (i := 434) (by rw [show 2*434 = 868 by decide, phi868]; decide +kernel)
theorem cell435 : Covered 435 436 := singleton (i := 435) (by rw [show 2*435 = 870 by decide, phi870]; decide +kernel)
end GoldbachEnergy
