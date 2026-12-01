import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_37
import TotientGrid_L3_38
import TotientGrid_L3_73
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2090 : Nat.totient 2090 = 720 := step (p := 2) (m := 1045) (by decide +kernel) (by decide) phi1045 (by decide +kernel)
theorem cell1046 : Covered 1046 1047 := singleton (i := 1046) (by rw [show 2*1046 = 2092 by decide, phi2092]; decide +kernel)
theorem cell1047 : Covered 1047 1048 := singleton (i := 1047) (by rw [show 2*1047 = 2094 by decide, phi2094]; decide +kernel)
theorem phi2104 : Nat.totient 2104 = 1048 := step (p := 2) (m := 1052) (by decide +kernel) (by decide) phi1052 (by decide +kernel)
theorem phi2108 : Nat.totient 2108 = 960 := step (p := 2) (m := 1054) (by decide +kernel) (by decide) phi1054 (by decide +kernel)
theorem cell1055 : Covered 1055 1056 := singleton (i := 1055) (by rw [show 2*1055 = 2110 by decide, phi2110]; decide +kernel)
theorem cell1057 : Covered 1057 1058 := singleton (i := 1057) (by rw [show 2*1057 = 2114 by decide, phi2114]; decide +kernel)
theorem phi2116 : Nat.totient 2116 = 1012 := step (p := 2) (m := 1058) (by decide +kernel) (by decide) phi1058 (by decide +kernel)
end GoldbachEnergy
