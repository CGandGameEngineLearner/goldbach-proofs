import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_47
import TotientGrid_L4_49
import TotientGrid_L6_30
import TotientGrid_L6_31
import TotientGrid_L6_32
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid666x668 : Covered 666 668 := pair cell666 cell667
theorem cell675 : Covered 675 676 := singleton (i := 675) (by rw [show 2*675 = 1350 by decide, phi1350]; decide +kernel)
theorem cell680 : Covered 680 681 := singleton (i := 680) (by rw [show 2*680 = 1360 by decide, phi1360]; decide +kernel)
theorem cell684 : Covered 684 685 := singleton (i := 684) (by rw [show 2*684 = 1368 by decide, phi1368]; decide +kernel)
theorem grid686x688 : Covered 686 688 := pair cell686 cell687
theorem cell688 : Covered 688 689 := singleton (i := 688) (by rw [show 2*688 = 1376 by decide, phi1376]; decide +kernel)
theorem grid689x691 : Covered 689 691 := pair cell689 cell690
theorem grid693x695 : Covered 693 695 := pair cell693 cell694
end GoldbachEnergy
