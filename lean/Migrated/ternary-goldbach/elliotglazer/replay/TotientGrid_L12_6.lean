import Totient
import TotientGrid_L0_0
import TotientGrid_L10_12
import TotientGrid_L10_13
import TotientGrid_L10_14
import TotientGrid_L11_8
import TotientGrid_L11_9
import TotientGrid_L1_0
import TotientGrid_L6_45
import TotientGrid_L6_47
import TotientGrid_L7_34
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid928x937 : Covered 928 937 := pair grid928x932 grid932x937
theorem grid960x965 : Covered 960 965 := pair grid960x962 grid962x965
theorem grid969x974 : Covered 969 974 := pair grid969x971 grid971x974
theorem grid992x1001 : Covered 992 1001 := pair grid992x996 grid996x1001
theorem grid1005x1010 : Covered 1005 1010 := pair grid1005x1007 grid1007x1010
theorem cell1024 : Covered 1024 1025 := singleton (i := 1024) (by rw [show 2*1024 = 2048 by decide, phi2048]; decide +kernel)
theorem grid1038x1056 : Covered 1038 1056 := pair grid1038x1047 grid1047x1056
theorem grid1056x1065 : Covered 1056 1065 := pair grid1056x1060 grid1060x1065
end GoldbachEnergy
