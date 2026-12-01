import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L1_1
import TotientGrid_L1_2
import TotientGrid_L1_4
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi129 : Nat.totient 129 = 84 := step (p := 3) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi262 : Nat.totient 262 = 130 := step (p := 2) (m := 131) (by decide +kernel) (by decide) phi131 (by decide +kernel)
theorem phi133 : Nat.totient 133 = 108 := step (p := 7) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi274 : Nat.totient 274 = 136 := step (p := 2) (m := 137) (by decide +kernel) (by decide) phi137 (by decide +kernel)
theorem phi278 : Nat.totient 278 = 138 := step (p := 2) (m := 139) (by decide +kernel) (by decide) phi139 (by decide +kernel)
theorem phi141 : Nat.totient 141 = 92 := step (p := 3) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem phi143 : Nat.totient 143 = 120 := step (p := 11) (m := 13) (by decide +kernel) (by decide) phi13 (by decide +kernel)
theorem phi145 : Nat.totient 145 = 112 := step (p := 5) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
end GoldbachEnergy
