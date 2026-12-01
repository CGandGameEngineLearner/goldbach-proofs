import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_53
import TotientGrid_L4_55
import TotientGrid_L5_43
import TotientGrid_L6_35
import TotientGrid_L7_26
import TotientGrid_L7_27
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid750x752 : Covered 750 752 := pair cell750 cell751
theorem grid752x755 : Covered 752 755 := pair cell752 grid753x755
theorem cell756 : Covered 756 757 := singleton (i := 756) (by rw [show 2*756 = 1512 by decide, phi1512]; decide +kernel)
theorem grid759x761 : Covered 759 761 := pair cell759 cell760
theorem grid764x768 : Covered 764 768 := pair grid764x766 grid766x768
theorem grid773x777 : Covered 773 777 := pair grid773x775 grid775x777
theorem grid780x782 : Covered 780 782 := pair cell780 cell781
theorem cell784 : Covered 784 785 := singleton (i := 784) (by rw [show 2*784 = 1568 by decide, phi1568]; decide +kernel)
end GoldbachEnergy
