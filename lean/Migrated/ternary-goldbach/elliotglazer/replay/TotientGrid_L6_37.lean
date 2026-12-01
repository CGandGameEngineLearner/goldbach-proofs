import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_55
import TotientGrid_L3_56
import TotientGrid_L4_56
import TotientGrid_L4_57
import TotientGrid_L5_44
import TotientGrid_L5_45
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid786x788 : Covered 786 788 := pair cell786 cell787
theorem grid789x791 : Covered 789 791 := pair cell789 cell790
theorem grid794x796 : Covered 794 796 := pair cell794 cell795
theorem grid796x798 : Covered 796 798 := pair cell796 cell797
theorem cell798 : Covered 798 799 := singleton (i := 798) (by rw [show 2*798 = 1596 by decide, phi1596]; decide +kernel)
theorem grid801x803 : Covered 801 803 := pair cell801 cell802
theorem cell804 : Covered 804 805 := singleton (i := 804) (by rw [show 2*804 = 1608 by decide, phi1608]; decide +kernel)
theorem grid805x807 : Covered 805 807 := pair cell805 cell806
end GoldbachEnergy
