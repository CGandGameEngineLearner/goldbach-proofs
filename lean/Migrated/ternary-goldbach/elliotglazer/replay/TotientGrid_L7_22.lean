import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_47
import TotientGrid_L4_45
import TotientGrid_L5_37
import TotientGrid_L5_38
import TotientGrid_L6_29
import TotientGrid_L6_30
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid635x637 : Covered 635 637 := pair cell635 cell636
theorem grid644x646 : Covered 644 646 := pair cell644 cell645
theorem grid650x652 : Covered 650 652 := pair cell650 cell651
theorem grid652x655 : Covered 652 655 := pair cell652 grid653x655
theorem cell656 : Covered 656 657 := singleton (i := 656) (by rw [show 2*656 = 1312 by decide, phi1312]; decide +kernel)
theorem cell660 : Covered 660 661 := singleton (i := 660) (by rw [show 2*660 = 1320 by decide, phi1320]; decide +kernel)
theorem grid661x664 : Covered 661 664 := pair cell661 grid662x664
theorem grid664x666 : Covered 664 666 := pair cell664 cell665
end GoldbachEnergy
