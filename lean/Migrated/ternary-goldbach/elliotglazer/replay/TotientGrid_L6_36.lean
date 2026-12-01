import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_55
import TotientGrid_L5_22
import TotientGrid_L5_43
import TotientGrid_L5_44
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell765 : Covered 765 766 := singleton (i := 765) (by rw [show 2*765 = 1530 by decide, phi1530]; decide +kernel)
theorem cell770 : Covered 770 771 := singleton (i := 770) (by rw [show 2*770 = 1540 by decide, phi1540]; decide +kernel)
theorem grid771x773 : Covered 771 773 := pair cell771 cell772
theorem cell774 : Covered 774 775 := singleton (i := 774) (by rw [show 2*774 = 1548 by decide, phi1548]; decide +kernel)
theorem cell776 : Covered 776 777 := singleton (i := 776) (by rw [show 2*776 = 1552 by decide, phi1552]; decide +kernel)
theorem grid777x779 : Covered 777 779 := pair cell777 cell778
theorem phi1560 : Nat.totient 1560 = 384 := step (p := 2) (m := 780) (by decide +kernel) (by decide) phi780 (by decide +kernel)
theorem cell783 : Covered 783 784 := singleton (i := 783) (by rw [show 2*783 = 1566 by decide, phi1566]; decide +kernel)
end GoldbachEnergy
