import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_38
import TotientGrid_L4_75
import TotientGrid_L4_76
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell1054 : Covered 1054 1055 := singleton (i := 1054) (by rw [show 2*1054 = 2108 by decide, phi2108]; decide +kernel)
theorem cell1058 : Covered 1058 1059 := singleton (i := 1058) (by rw [show 2*1058 = 2116 by decide, phi2116]; decide +kernel)
theorem phi2120 : Nat.totient 2120 = 832 := step (p := 2) (m := 1060) (by decide +kernel) (by decide) phi1060 (by decide +kernel)
theorem phi2124 : Nat.totient 2124 = 696 := step (p := 2) (m := 1062) (by decide +kernel) (by decide) phi1062 (by decide +kernel)
theorem cell1065 : Covered 1065 1066 := singleton (i := 1065) (by rw [show 2*1065 = 2130 by decide, phi2130]; decide +kernel)
theorem cell1066 : Covered 1066 1067 := singleton (i := 1066) (by rw [show 2*1066 = 2132 by decide, phi2132]; decide +kernel)
theorem phi2136 : Nat.totient 2136 = 704 := step (p := 2) (m := 1068) (by decide +kernel) (by decide) phi1068 (by decide +kernel)
theorem cell1070 : Covered 1070 1071 := singleton (i := 1070) (by rw [show 2*1070 = 2140 by decide, phi2140]; decide +kernel)
end GoldbachEnergy
