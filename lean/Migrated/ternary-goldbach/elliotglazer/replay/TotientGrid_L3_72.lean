import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_25
import TotientGrid_L2_47
import TotientGrid_L2_48
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2054 : Nat.totient 2054 = 936 := step (p := 2) (m := 1027) (by decide +kernel) (by decide) phi1027 (by decide +kernel)
theorem cell1031 : Covered 1031 1032 := singleton (i := 1031) (by rw [show 2*1031 = 2062 by decide, phi2062]; decide +kernel)
theorem cell1033 : Covered 1033 1034 := singleton (i := 1033) (by rw [show 2*1033 = 2066 by decide, phi2066]; decide +kernel)
theorem phi2074 : Nat.totient 2074 = 960 := step (p := 2) (m := 1037) (by decide +kernel) (by decide) phi1037 (by decide +kernel)
theorem cell1039 : Covered 1039 1040 := singleton (i := 1039) (by rw [show 2*1039 = 2078 by decide, phi2078]; decide +kernel)
theorem phi2082 : Nat.totient 2082 = 692 := step (p := 2) (m := 1041) (by decide +kernel) (by decide) phi1041 (by decide +kernel)
theorem phi2084 : Nat.totient 2084 = 1040 := step (p := 2) (m := 1042) (by decide +kernel) (by decide) phi1042 (by decide +kernel)
theorem phi2086 : Nat.totient 2086 = 888 := step (p := 2) (m := 1043) (by decide +kernel) (by decide) phi1043 (by decide +kernel)
end GoldbachEnergy
