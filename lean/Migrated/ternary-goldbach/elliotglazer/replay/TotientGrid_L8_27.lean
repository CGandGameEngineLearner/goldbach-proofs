import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_71
import TotientGrid_L3_72
import TotientGrid_L6_47
import TotientGrid_L6_48
import TotientGrid_L6_49
import TotientGrid_L7_17
import TotientGrid_L7_35
import TotientGrid_L7_36
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2016 : Nat.totient 2016 = 576 := step (p := 2) (m := 1008) (by decide +kernel) (by decide) phi1008 (by decide +kernel)
theorem grid1012x1015 : Covered 1012 1015 := pair cell1012 grid1013x1015
theorem grid1015x1020 : Covered 1015 1020 := pair grid1015x1017 grid1017x1020
theorem grid1020x1022 : Covered 1020 1022 := pair cell1020 cell1021
theorem grid1026x1029 : Covered 1026 1029 := pair cell1026 grid1027x1029
theorem grid1031x1033 : Covered 1031 1033 := pair cell1031 cell1032
theorem grid1035x1038 : Covered 1035 1038 := pair cell1035 grid1036x1038
theorem cell1040 : Covered 1040 1041 := singleton (i := 1040) (by rw [show 2*1040 = 2080 by decide, phi2080]; decide +kernel)
end GoldbachEnergy
