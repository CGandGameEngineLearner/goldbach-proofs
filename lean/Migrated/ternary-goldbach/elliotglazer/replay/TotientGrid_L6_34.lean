import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_52
import TotientGrid_L5_13
import TotientGrid_L5_20
import TotientGrid_L5_41
import TotientGrid_L5_42
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1456 : Nat.totient 1456 = 576 := step (p := 2) (m := 728) (by decide +kernel) (by decide) phi728 (by decide +kernel)
theorem phi729 : Nat.totient 729 = 486 := step (p := 3) (m := 243) (by decide +kernel) (by decide) phi243 (by decide +kernel)
theorem grid730x732 : Covered 730 732 := pair cell730 cell731
theorem cell732 : Covered 732 733 := singleton (i := 732) (by rw [show 2*732 = 1464 by decide, phi1464]; decide +kernel)
theorem cell735 : Covered 735 736 := singleton (i := 735) (by rw [show 2*735 = 1470 by decide, phi1470]; decide +kernel)
theorem cell738 : Covered 738 739 := singleton (i := 738) (by rw [show 2*738 = 1476 by decide, phi1476]; decide +kernel)
theorem cell740 : Covered 740 741 := singleton (i := 740) (by rw [show 2*740 = 1480 by decide, phi1480]; decide +kernel)
theorem grid741x743 : Covered 741 743 := pair cell741 cell742
end GoldbachEnergy
