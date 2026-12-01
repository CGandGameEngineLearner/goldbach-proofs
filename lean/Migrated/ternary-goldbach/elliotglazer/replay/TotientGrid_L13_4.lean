import Totient
import TotientGrid_L0_0
import TotientGrid_L10_15
import TotientGrid_L11_8
import TotientGrid_L11_9
import TotientGrid_L12_6
import TotientGrid_L12_7
import TotientGrid_L1_0
import TotientGrid_L5_58
import TotientGrid_L7_34
import TotientGrid_L7_35
import TotientGrid_L9_18
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid956x965 : Covered 956 965 := pair grid956x960 grid960x965
theorem grid965x974 : Covered 965 974 := pair grid965x969 grid969x974
theorem grid983x1001 : Covered 983 1001 := pair grid983x992 grid992x1001
theorem grid1001x1010 : Covered 1001 1010 := pair grid1001x1005 grid1005x1010
theorem grid1024x1026 : Covered 1024 1026 := pair cell1024 cell1025
theorem grid1056x1074 : Covered 1056 1074 := pair grid1056x1065 grid1065x1074
theorem grid1074x1093 : Covered 1074 1093 := pair grid1074x1083 grid1083x1093
theorem grid1111x1129 : Covered 1111 1129 := pair grid1111x1120 grid1120x1129
end GoldbachEnergy
