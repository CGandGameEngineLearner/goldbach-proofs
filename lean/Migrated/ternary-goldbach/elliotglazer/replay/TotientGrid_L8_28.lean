import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_73
import TotientGrid_L3_74
import TotientGrid_L4_76
import TotientGrid_L6_49
import TotientGrid_L6_50
import TotientGrid_L7_18
import TotientGrid_L7_36
import TotientGrid_L7_37
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1044x1047 : Covered 1044 1047 := pair cell1044 grid1045x1047
theorem grid1049x1051 : Covered 1049 1051 := pair cell1049 cell1050
theorem grid1053x1056 : Covered 1053 1056 := pair cell1053 grid1054x1056
theorem phi2112 : Nat.totient 2112 = 640 := step (p := 2) (m := 1056) (by decide +kernel) (by decide) phi1056 (by decide +kernel)
theorem grid1063x1065 : Covered 1063 1065 := pair cell1063 cell1064
theorem grid1065x1069 : Covered 1065 1069 := pair grid1065x1067 grid1067x1069
theorem grid1072x1074 : Covered 1072 1074 := pair cell1072 cell1073
theorem phi2160 : Nat.totient 2160 = 576 := step (p := 2) (m := 1080) (by decide +kernel) (by decide) phi1080 (by decide +kernel)
end GoldbachEnergy
