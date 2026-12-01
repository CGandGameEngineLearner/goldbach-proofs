import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_62
import TotientGrid_L3_64
import TotientGrid_L4_65
import TotientGrid_L5_50
import TotientGrid_L6_42
import TotientGrid_L7_31
import TotientGrid_L7_32
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid887x889 : Covered 887 889 := pair cell887 cell888
theorem grid890x892 : Covered 890 892 := pair cell890 cell891
theorem cell900 : Covered 900 901 := singleton (i := 900) (by rw [show 2*900 = 1800 by decide, phi1800]; decide +kernel)
theorem grid901x905 : Covered 901 905 := pair grid901x903 grid903x905
theorem grid905x910 : Covered 905 910 := pair grid905x907 grid907x910
theorem cell912 : Covered 912 913 := singleton (i := 912) (by rw [show 2*912 = 1824 by decide, phi1824]; decide +kernel)
theorem grid917x919 : Covered 917 919 := pair cell917 cell918
theorem grid919x921 : Covered 919 921 := pair cell919 cell920
end GoldbachEnergy
