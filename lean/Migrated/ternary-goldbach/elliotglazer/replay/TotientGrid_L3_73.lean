import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_10
import TotientGrid_L2_25
import TotientGrid_L2_48
import TotientGrid_L2_49
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1045 : Nat.totient 1045 = 720 := step (p := 5) (m := 209) (by decide +kernel) (by decide) phi209 (by decide +kernel)
theorem phi2092 : Nat.totient 2092 = 1044 := step (p := 2) (m := 1046) (by decide +kernel) (by decide) phi1046 (by decide +kernel)
theorem phi2094 : Nat.totient 2094 = 696 := step (p := 2) (m := 1047) (by decide +kernel) (by decide) phi1047 (by decide +kernel)
theorem cell1049 : Covered 1049 1050 := singleton (i := 1049) (by rw [show 2*1049 = 2098 by decide, phi2098]; decide +kernel)
theorem cell1051 : Covered 1051 1052 := singleton (i := 1051) (by rw [show 2*1051 = 2102 by decide, phi2102]; decide +kernel)
theorem phi2110 : Nat.totient 2110 = 840 := step (p := 2) (m := 1055) (by decide +kernel) (by decide) phi1055 (by decide +kernel)
theorem phi2114 : Nat.totient 2114 = 900 := step (p := 2) (m := 1057) (by decide +kernel) (by decide) phi1057 (by decide +kernel)
theorem phi2118 : Nat.totient 2118 = 704 := step (p := 2) (m := 1059) (by decide +kernel) (by decide) phi1059 (by decide +kernel)
end GoldbachEnergy
