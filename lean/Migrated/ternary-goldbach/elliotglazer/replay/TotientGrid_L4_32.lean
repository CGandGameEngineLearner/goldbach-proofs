import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_17
import TotientGrid_L3_32
import TotientGrid_L3_33
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi884 : Nat.totient 884 = 384 := step (p := 2) (m := 442) (by decide +kernel) (by decide) phi442 (by decide +kernel)
theorem cell445 : Covered 445 446 := singleton (i := 445) (by rw [show 2*445 = 890 by decide, phi890]; decide +kernel)
theorem cell446 : Covered 446 447 := singleton (i := 446) (by rw [show 2*446 = 892 by decide, phi892]; decide +kernel)
theorem cell447 : Covered 447 448 := singleton (i := 447) (by rw [show 2*447 = 894 by decide, phi894]; decide +kernel)
theorem cell451 : Covered 451 452 := singleton (i := 451) (by rw [show 2*451 = 902 by decide, phi902]; decide +kernel)
theorem phi904 : Nat.totient 904 = 448 := step (p := 2) (m := 452) (by decide +kernel) (by decide) phi452 (by decide +kernel)
theorem cell453 : Covered 453 454 := singleton (i := 453) (by rw [show 2*453 = 906 by decide, phi906]; decide +kernel)
theorem cell454 : Covered 454 455 := singleton (i := 454) (by rw [show 2*454 = 908 by decide, phi908]; decide +kernel)
end GoldbachEnergy
