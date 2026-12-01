import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_25
import TotientGrid_L4_37
import TotientGrid_L4_74
import TotientGrid_L4_75
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2070 : Nat.totient 2070 = 528 := step (p := 2) (m := 1035) (by decide +kernel) (by decide) phi1035 (by decide +kernel)
theorem phi2072 : Nat.totient 2072 = 864 := step (p := 2) (m := 1036) (by decide +kernel) (by decide) phi1036 (by decide +kernel)
theorem cell1038 : Covered 1038 1039 := singleton (i := 1038) (by rw [show 2*1038 = 2076 by decide, phi2076]; decide +kernel)
theorem grid1042x1044 : Covered 1042 1044 := pair cell1042 cell1043
theorem cell1045 : Covered 1045 1046 := singleton (i := 1045) (by rw [show 2*1045 = 2090 by decide, phi2090]; decide +kernel)
theorem phi2096 : Nat.totient 2096 = 1040 := step (p := 2) (m := 1048) (by decide +kernel) (by decide) phi1048 (by decide +kernel)
theorem cell1052 : Covered 1052 1053 := singleton (i := 1052) (by rw [show 2*1052 = 2104 by decide, phi2104]; decide +kernel)
theorem phi1053 : Nat.totient 1053 = 648 := step (p := 3) (m := 351) (by decide +kernel) (by decide) phi351 (by decide +kernel)
end GoldbachEnergy
