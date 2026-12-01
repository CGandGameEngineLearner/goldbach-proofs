import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_73
import TotientGrid_L4_75
import TotientGrid_L4_76
import TotientGrid_L5_30
import TotientGrid_L5_59
import TotientGrid_L5_60
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1051x1053 : Covered 1051 1053 := pair cell1051 cell1052
theorem phi2106 : Nat.totient 2106 = 648 := step (p := 2) (m := 1053) (by decide +kernel) (by decide) phi1053 (by decide +kernel)
theorem grid1054x1056 : Covered 1054 1056 := pair cell1054 cell1055
theorem grid1058x1060 : Covered 1058 1060 := pair cell1058 cell1059
theorem cell1060 : Covered 1060 1061 := singleton (i := 1060) (by rw [show 2*1060 = 2120 by decide, phi2120]; decide +kernel)
theorem cell1062 : Covered 1062 1063 := singleton (i := 1062) (by rw [show 2*1062 = 2124 by decide, phi2124]; decide +kernel)
theorem phi2128 : Nat.totient 2128 = 864 := step (p := 2) (m := 1064) (by decide +kernel) (by decide) phi1064 (by decide +kernel)
theorem grid1065x1067 : Covered 1065 1067 := pair cell1065 cell1066
end GoldbachEnergy
