import Totient
import TotientGrid_L0_0
import TotientGrid_L2_1
import TotientGrid_L2_2
import TotientGrid_L2_3
import TotientGrid_L2_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi230 : Nat.totient 230 = 88 := step (p := 2) (m := 115) (by decide +kernel) (by decide) phi115 (by decide +kernel)
theorem phi117 : Nat.totient 117 = 72 := step (p := 3) (m := 39) (by decide +kernel) (by decide) phi39 (by decide +kernel)
theorem phi236 : Nat.totient 236 = 116 := step (p := 2) (m := 118) (by decide +kernel) (by decide) phi118 (by decide +kernel)
theorem phi238 : Nat.totient 238 = 96 := step (p := 2) (m := 119) (by decide +kernel) (by decide) phi119 (by decide +kernel)
theorem phi242 : Nat.totient 242 = 110 := step (p := 2) (m := 121) (by decide +kernel) (by decide) phi121 (by decide +kernel)
theorem phi244 : Nat.totient 244 = 120 := step (p := 2) (m := 122) (by decide +kernel) (by decide) phi122 (by decide +kernel)
theorem phi246 : Nat.totient 246 = 80 := step (p := 2) (m := 123) (by decide +kernel) (by decide) phi123 (by decide +kernel)
theorem phi125 : Nat.totient 125 = 100 := step (p := 5) (m := 25) (by decide +kernel) (by decide) phi25 (by decide +kernel)
end GoldbachEnergy
