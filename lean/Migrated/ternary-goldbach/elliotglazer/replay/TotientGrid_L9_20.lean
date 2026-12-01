import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_74
import TotientGrid_L5_59
import TotientGrid_L6_50
import TotientGrid_L6_51
import TotientGrid_L7_37
import TotientGrid_L8_27
import TotientGrid_L8_28
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1040x1042 : Covered 1040 1042 := pair cell1040 cell1041
theorem grid1042x1047 : Covered 1042 1047 := pair grid1042x1044 grid1044x1047
theorem grid1047x1051 : Covered 1047 1051 := pair grid1047x1049 grid1049x1051
theorem grid1051x1056 : Covered 1051 1056 := pair grid1051x1053 grid1053x1056
theorem cell1056 : Covered 1056 1057 := singleton (i := 1056) (by rw [show 2*1056 = 2112 by decide, phi2112]; decide +kernel)
theorem grid1062x1065 : Covered 1062 1065 := pair cell1062 grid1063x1065
theorem grid1071x1074 : Covered 1071 1074 := pair cell1071 grid1072x1074
theorem cell1080 : Covered 1080 1081 := singleton (i := 1080) (by rw [show 2*1080 = 2160 by decide, phi2160]; decide +kernel)
end GoldbachEnergy
