import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_25
import TotientGrid_L3_37
import TotientGrid_L3_72
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2060 : Nat.totient 2060 = 816 := step (p := 2) (m := 1030) (by decide +kernel) (by decide) phi1030 (by decide +kernel)
theorem phi2068 : Nat.totient 2068 = 920 := step (p := 2) (m := 1034) (by decide +kernel) (by decide) phi1034 (by decide +kernel)
theorem phi1035 : Nat.totient 1035 = 528 := step (p := 3) (m := 345) (by decide +kernel) (by decide) phi345 (by decide +kernel)
theorem cell1037 : Covered 1037 1038 := singleton (i := 1037) (by rw [show 2*1037 = 2074 by decide, phi2074]; decide +kernel)
theorem phi2076 : Nat.totient 2076 = 688 := step (p := 2) (m := 1038) (by decide +kernel) (by decide) phi1038 (by decide +kernel)
theorem cell1041 : Covered 1041 1042 := singleton (i := 1041) (by rw [show 2*1041 = 2082 by decide, phi2082]; decide +kernel)
theorem cell1042 : Covered 1042 1043 := singleton (i := 1042) (by rw [show 2*1042 = 2084 by decide, phi2084]; decide +kernel)
theorem cell1043 : Covered 1043 1044 := singleton (i := 1043) (by rw [show 2*1043 = 2086 by decide, phi2086]; decide +kernel)
end GoldbachEnergy
