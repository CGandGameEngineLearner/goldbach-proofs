import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_48
import TotientGrid_L5_38
import TotientGrid_L6_29
import TotientGrid_L6_30
import TotientGrid_L6_31
import TotientGrid_L7_22
import TotientGrid_L8_16
import TotientGrid_L8_17
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid641x646 : Covered 641 646 := pair grid641x643 grid643x646
theorem cell648 : Covered 648 649 := singleton (i := 648) (by rw [show 2*648 = 1296 by decide, phi1296]; decide +kernel)
theorem grid655x659 : Covered 655 659 := pair grid655x657 grid657x659
theorem grid659x664 : Covered 659 664 := pair grid659x661 grid661x664
theorem cell672 : Covered 672 673 := singleton (i := 672) (by rw [show 2*672 = 1344 by decide, phi1344]; decide +kernel)
theorem grid673x677 : Covered 673 677 := pair grid673x675 grid675x677
theorem grid679x682 : Covered 679 682 := pair cell679 grid680x682
theorem grid682x686 : Covered 682 686 := pair grid682x684 grid684x686
end GoldbachEnergy
