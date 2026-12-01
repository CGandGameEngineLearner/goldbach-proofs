import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_54
import TotientGrid_L5_43
import TotientGrid_L6_17
import TotientGrid_L6_35
import TotientGrid_L6_36
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell750 : Covered 750 751 := singleton (i := 750) (by rw [show 2*750 = 1500 by decide, phi1500]; decide +kernel)
theorem cell752 : Covered 752 753 := singleton (i := 752) (by rw [show 2*752 = 1504 by decide, phi1504]; decide +kernel)
theorem phi1512 : Nat.totient 1512 = 432 := step (p := 2) (m := 756) (by decide +kernel) (by decide) phi756 (by decide +kernel)
theorem cell760 : Covered 760 761 := singleton (i := 760) (by rw [show 2*760 = 1520 by decide, phi1520]; decide +kernel)
theorem grid761x764 : Covered 761 764 := pair cell761 grid762x764
theorem grid764x766 : Covered 764 766 := pair cell764 cell765
theorem grid770x773 : Covered 770 773 := pair cell770 grid771x773
theorem grid773x775 : Covered 773 775 := pair cell773 cell774
end GoldbachEnergy
