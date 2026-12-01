import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_26
import TotientGrid_L3_38
import TotientGrid_L3_73
import TotientGrid_L3_74
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell1059 : Covered 1059 1060 := singleton (i := 1059) (by rw [show 2*1059 = 2118 by decide, phi2118]; decide +kernel)
theorem phi2130 : Nat.totient 2130 = 560 := step (p := 2) (m := 1065) (by decide +kernel) (by decide) phi1065 (by decide +kernel)
theorem phi2132 : Nat.totient 2132 = 960 := step (p := 2) (m := 1066) (by decide +kernel) (by decide) phi1066 (by decide +kernel)
theorem cell1067 : Covered 1067 1068 := singleton (i := 1067) (by rw [show 2*1067 = 2134 by decide, phi2134]; decide +kernel)
theorem phi2140 : Nat.totient 2140 = 848 := step (p := 2) (m := 1070) (by decide +kernel) (by decide) phi1070 (by decide +kernel)
theorem phi1071 : Nat.totient 1071 = 576 := step (p := 3) (m := 357) (by decide +kernel) (by decide) phi357 (by decide +kernel)
theorem cell1073 : Covered 1073 1074 := singleton (i := 1073) (by rw [show 2*1073 = 2146 by decide, phi2146]; decide +kernel)
theorem phi2148 : Nat.totient 2148 = 712 := step (p := 2) (m := 1074) (by decide +kernel) (by decide) phi1074 (by decide +kernel)
end GoldbachEnergy
