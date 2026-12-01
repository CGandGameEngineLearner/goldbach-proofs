import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_74
import TotientGrid_L4_77
import TotientGrid_L5_30
import TotientGrid_L5_60
import TotientGrid_L5_61
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell1068 : Covered 1068 1069 := singleton (i := 1068) (by rw [show 2*1068 = 2136 by decide, phi2136]; decide +kernel)
theorem grid1069x1071 : Covered 1069 1071 := pair cell1069 cell1070
theorem cell1071 : Covered 1071 1072 := singleton (i := 1071) (by rw [show 2*1071 = 2142 by decide, phi2142]; decide +kernel)
theorem phi2144 : Nat.totient 2144 = 1056 := step (p := 2) (m := 1072) (by decide +kernel) (by decide) phi1072 (by decide +kernel)
theorem grid1074x1076 : Covered 1074 1076 := pair cell1074 cell1075
theorem grid1076x1078 : Covered 1076 1078 := pair cell1076 cell1077
theorem cell1078 : Covered 1078 1079 := singleton (i := 1078) (by rw [show 2*1078 = 2156 by decide, phi2156]; decide +kernel)
theorem grid1083x1085 : Covered 1083 1085 := pair cell1083 cell1084
end GoldbachEnergy
