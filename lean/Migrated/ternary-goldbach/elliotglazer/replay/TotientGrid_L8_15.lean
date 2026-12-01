import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_42
import TotientGrid_L5_34
import TotientGrid_L6_25
import TotientGrid_L6_26
import TotientGrid_L7_19
import TotientGrid_L7_20
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid570x573 : Covered 570 573 := pair cell570 grid571x573
theorem grid578x583 : Covered 578 583 := pair grid578x580 grid580x583
theorem grid583x587 : Covered 583 587 := pair grid583x585 grid585x587
theorem grid587x589 : Covered 587 589 := pair cell587 cell588
theorem grid592x594 : Covered 592 594 := pair cell592 cell593
theorem grid594x596 : Covered 594 596 := pair cell594 cell595
theorem cell600 : Covered 600 601 := singleton (i := 600) (by rw [show 2*600 = 1200 by decide, phi1200]; decide +kernel)
theorem cell608 : Covered 608 609 := singleton (i := 608) (by rw [show 2*608 = 1216 by decide, phi1216]; decide +kernel)
end GoldbachEnergy
