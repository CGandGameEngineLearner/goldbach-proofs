import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_11
import TotientGrid_L2_18
import TotientGrid_L2_26
import TotientGrid_L2_50
import TotientGrid_L2_51
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2188 : Nat.totient 2188 = 1092 := step (p := 2) (m := 1094) (by decide +kernel) (by decide) phi1094 (by decide +kernel)
theorem phi1095 : Nat.totient 1095 = 576 := step (p := 3) (m := 365) (by decide +kernel) (by decide) phi365 (by decide +kernel)
theorem cell1097 : Covered 1097 1098 := singleton (i := 1097) (by rw [show 2*1097 = 2194 by decide, phi2194]; decide +kernel)
theorem phi2198 : Nat.totient 2198 = 936 := step (p := 2) (m := 1099) (by decide +kernel) (by decide) phi1099 (by decide +kernel)
theorem phi2202 : Nat.totient 2202 = 732 := step (p := 2) (m := 1101) (by decide +kernel) (by decide) phi1101 (by decide +kernel)
theorem cell1103 : Covered 1103 1104 := singleton (i := 1103) (by rw [show 2*1103 = 2206 by decide, phi2206]; decide +kernel)
theorem phi1105 : Nat.totient 1105 = 768 := step (p := 5) (m := 221) (by decide +kernel) (by decide) phi221 (by decide +kernel)
theorem cell1109 : Covered 1109 1110 := singleton (i := 1109) (by rw [show 2*1109 = 2218 by decide, phi2218]; decide +kernel)
end GoldbachEnergy
