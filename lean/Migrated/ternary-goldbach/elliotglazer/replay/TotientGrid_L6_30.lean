import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_46
import TotientGrid_L4_47
import TotientGrid_L5_18
import TotientGrid_L5_37
import TotientGrid_L5_38
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell650 : Covered 650 651 := singleton (i := 650) (by rw [show 2*650 = 1300 by decide, phi1300]; decide +kernel)
theorem grid653x655 : Covered 653 655 := pair cell653 cell654
theorem phi1312 : Nat.totient 1312 = 640 := step (p := 2) (m := 656) (by decide +kernel) (by decide) phi656 (by decide +kernel)
theorem grid657x659 : Covered 657 659 := pair cell657 cell658
theorem phi1320 : Nat.totient 1320 = 320 := step (p := 2) (m := 660) (by decide +kernel) (by decide) phi660 (by decide +kernel)
theorem grid662x664 : Covered 662 664 := pair cell662 cell663
theorem cell664 : Covered 664 665 := singleton (i := 664) (by rw [show 2*664 = 1328 by decide, phi1328]; decide +kernel)
theorem cell666 : Covered 666 667 := singleton (i := 666) (by rw [show 2*666 = 1332 by decide, phi1332]; decide +kernel)
end GoldbachEnergy
