import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_74
import TotientGrid_L5_57
import TotientGrid_L5_58
import TotientGrid_L6_23
import TotientGrid_L6_48
import TotientGrid_L6_49
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1015x1017 : Covered 1015 1017 := pair cell1015 cell1016
theorem cell1020 : Covered 1020 1021 := singleton (i := 1020) (by rw [show 2*1020 = 2040 by decide, phi2040]; decide +kernel)
theorem cell1026 : Covered 1026 1027 := singleton (i := 1026) (by rw [show 2*1026 = 2052 by decide, phi2052]; decide +kernel)
theorem grid1029x1031 : Covered 1029 1031 := pair cell1029 cell1030
theorem cell1032 : Covered 1032 1033 := singleton (i := 1032) (by rw [show 2*1032 = 2064 by decide, phi2064]; decide +kernel)
theorem grid1036x1038 : Covered 1036 1038 := pair cell1036 cell1037
theorem phi2080 : Nat.totient 2080 = 768 := step (p := 2) (m := 1040) (by decide +kernel) (by decide) phi1040 (by decide +kernel)
theorem cell1044 : Covered 1044 1045 := singleton (i := 1044) (by rw [show 2*1044 = 2088 by decide, phi2088]; decide +kernel)
end GoldbachEnergy
