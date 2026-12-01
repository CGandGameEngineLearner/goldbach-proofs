import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_26
import TotientGrid_L3_39
import TotientGrid_L3_75
import TotientGrid_L3_76
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2170 : Nat.totient 2170 = 720 := step (p := 2) (m := 1085) (by decide +kernel) (by decide) phi1085 (by decide +kernel)
theorem phi2172 : Nat.totient 2172 = 720 := step (p := 2) (m := 1086) (by decide +kernel) (by decide) phi1086 (by decide +kernel)
theorem phi1089 : Nat.totient 1089 = 660 := step (p := 3) (m := 363) (by decide +kernel) (by decide) phi363 (by decide +kernel)
theorem phi2180 : Nat.totient 2180 = 864 := step (p := 2) (m := 1090) (by decide +kernel) (by decide) phi1090 (by decide +kernel)
theorem cell1094 : Covered 1094 1095 := singleton (i := 1094) (by rw [show 2*1094 = 2188 by decide, phi2188]; decide +kernel)
theorem phi2190 : Nat.totient 2190 = 576 := step (p := 2) (m := 1095) (by decide +kernel) (by decide) phi1095 (by decide +kernel)
theorem cell1099 : Covered 1099 1100 := singleton (i := 1099) (by rw [show 2*1099 = 2198 by decide, phi2198]; decide +kernel)
theorem cell1101 : Covered 1101 1102 := singleton (i := 1101) (by rw [show 2*1101 = 2202 by decide, phi2202]; decide +kernel)
end GoldbachEnergy
