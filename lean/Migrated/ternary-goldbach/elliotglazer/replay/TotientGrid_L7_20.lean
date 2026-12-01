import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_42
import TotientGrid_L6_13
import TotientGrid_L6_26
import TotientGrid_L6_27
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid585x587 : Covered 585 587 := pair cell585 cell586
theorem cell588 : Covered 588 589 := singleton (i := 588) (by rw [show 2*588 = 1176 by decide, phi1176]; decide +kernel)
theorem grid589x592 : Covered 589 592 := pair cell589 grid590x592
theorem cell592 : Covered 592 593 := singleton (i := 592) (by rw [show 2*592 = 1184 by decide, phi1184]; decide +kernel)
theorem cell594 : Covered 594 595 := singleton (i := 594) (by rw [show 2*594 = 1188 by decide, phi1188]; decide +kernel)
theorem phi1200 : Nat.totient 1200 = 320 := step (p := 2) (m := 600) (by decide +kernel) (by decide) phi600 (by decide +kernel)
theorem grid601x605 : Covered 601 605 := pair grid601x603 grid603x605
theorem phi1216 : Nat.totient 1216 = 576 := step (p := 2) (m := 608) (by decide +kernel) (by decide) phi608 (by decide +kernel)
end GoldbachEnergy
