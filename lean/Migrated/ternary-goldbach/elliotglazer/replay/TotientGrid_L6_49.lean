import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_72
import TotientGrid_L4_75
import TotientGrid_L5_29
import TotientGrid_L5_58
import TotientGrid_L5_59
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1033x1035 : Covered 1033 1035 := pair cell1033 cell1034
theorem cell1035 : Covered 1035 1036 := singleton (i := 1035) (by rw [show 2*1035 = 2070 by decide, phi2070]; decide +kernel)
theorem cell1036 : Covered 1036 1037 := singleton (i := 1036) (by rw [show 2*1036 = 2072 by decide, phi2072]; decide +kernel)
theorem grid1038x1040 : Covered 1038 1040 := pair cell1038 cell1039
theorem phi2088 : Nat.totient 2088 = 672 := step (p := 2) (m := 1044) (by decide +kernel) (by decide) phi1044 (by decide +kernel)
theorem grid1045x1047 : Covered 1045 1047 := pair cell1045 cell1046
theorem cell1048 : Covered 1048 1049 := singleton (i := 1048) (by rw [show 2*1048 = 2096 by decide, phi2096]; decide +kernel)
theorem phi2100 : Nat.totient 2100 = 480 := step (p := 2) (m := 1050) (by decide +kernel) (by decide) phi1050 (by decide +kernel)
end GoldbachEnergy
