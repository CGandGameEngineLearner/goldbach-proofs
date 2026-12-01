import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_75
import TotientGrid_L5_61
import TotientGrid_L6_49
import TotientGrid_L6_51
import TotientGrid_L7_37
import TotientGrid_L8_27
import TotientGrid_L9_19
import TotientGrid_L9_20
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1010x1020 : Covered 1010 1020 := pair grid1010x1015 grid1015x1020
theorem grid1029x1038 : Covered 1029 1038 := pair grid1029x1033 grid1033x1038
theorem grid1038x1042 : Covered 1038 1042 := pair grid1038x1040 grid1040x1042
theorem grid1047x1056 : Covered 1047 1056 := pair grid1047x1051 grid1051x1056
theorem grid1056x1058 : Covered 1056 1058 := pair cell1056 cell1057
theorem grid1060x1065 : Covered 1060 1065 := pair grid1060x1062 grid1062x1065
theorem grid1069x1074 : Covered 1069 1074 := pair grid1069x1071 grid1071x1074
theorem grid1080x1083 : Covered 1080 1083 := pair cell1080 grid1081x1083
end GoldbachEnergy
