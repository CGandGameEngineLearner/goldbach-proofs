import Totient
import TotientGrid_L0_0
import TotientGrid_L1_22
import TotientGrid_L1_4
import TotientGrid_L1_6
import TotientGrid_L1_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2078 : Nat.totient 2078 = 1038 := step (p := 2) (m := 1039) (by decide +kernel) (by decide) phi1039 (by decide +kernel)
theorem phi1041 : Nat.totient 1041 = 692 := step (p := 3) (m := 347) (by decide +kernel) (by decide) phi347 (by decide +kernel)
theorem phi1043 : Nat.totient 1043 = 888 := step (p := 7) (m := 149) (by decide +kernel) (by decide) phi149 (by decide +kernel)
theorem phi1047 : Nat.totient 1047 = 696 := step (p := 3) (m := 349) (by decide +kernel) (by decide) phi349 (by decide +kernel)
theorem phi2098 : Nat.totient 2098 = 1048 := step (p := 2) (m := 1049) (by decide +kernel) (by decide) phi1049 (by decide +kernel)
theorem phi2102 : Nat.totient 2102 = 1050 := step (p := 2) (m := 1051) (by decide +kernel) (by decide) phi1051 (by decide +kernel)
theorem phi1055 : Nat.totient 1055 = 840 := step (p := 5) (m := 211) (by decide +kernel) (by decide) phi211 (by decide +kernel)
theorem phi1057 : Nat.totient 1057 = 900 := step (p := 7) (m := 151) (by decide +kernel) (by decide) phi151 (by decide +kernel)
end GoldbachEnergy
