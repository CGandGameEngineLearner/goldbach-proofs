import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_12
import TotientGrid_L2_18
import TotientGrid_L2_34
import TotientGrid_L2_35
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell733 : Covered 733 734 := singleton (i := 733) (by rw [show 2*733 = 1466 by decide, phi1466]; decide +kernel)
theorem phi1468 : Nat.totient 1468 = 732 := step (p := 2) (m := 734) (by decide +kernel) (by decide) phi734 (by decide +kernel)
theorem phi1474 : Nat.totient 1474 = 660 := step (p := 2) (m := 737) (by decide +kernel) (by decide) phi737 (by decide +kernel)
theorem cell739 : Covered 739 740 := singleton (i := 739) (by rw [show 2*739 = 1478 by decide, phi1478]; decide +kernel)
theorem phi741 : Nat.totient 741 = 432 := step (p := 3) (m := 247) (by decide +kernel) (by decide) phi247 (by decide +kernel)
theorem cell743 : Covered 743 744 := singleton (i := 743) (by rw [show 2*743 = 1486 by decide, phi1486]; decide +kernel)
theorem phi1490 : Nat.totient 1490 = 592 := step (p := 2) (m := 745) (by decide +kernel) (by decide) phi745 (by decide +kernel)
theorem phi1492 : Nat.totient 1492 = 744 := step (p := 2) (m := 746) (by decide +kernel) (by decide) phi746 (by decide +kernel)
end GoldbachEnergy
