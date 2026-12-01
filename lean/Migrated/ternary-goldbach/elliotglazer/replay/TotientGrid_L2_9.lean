import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L1_1
import TotientGrid_L1_2
import TotientGrid_L1_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi169 : Nat.totient 169 = 156 := step (p := 13) (m := 13) (by decide +kernel) (by decide) phi13 (by decide +kernel)
theorem phi346 : Nat.totient 346 = 172 := step (p := 2) (m := 173) (by decide +kernel) (by decide) phi173 (by decide +kernel)
theorem phi177 : Nat.totient 177 = 116 := step (p := 3) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem phi358 : Nat.totient 358 = 178 := step (p := 2) (m := 179) (by decide +kernel) (by decide) phi179 (by decide +kernel)
theorem phi362 : Nat.totient 362 = 180 := step (p := 2) (m := 181) (by decide +kernel) (by decide) phi181 (by decide +kernel)
theorem phi183 : Nat.totient 183 = 120 := step (p := 3) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
theorem phi185 : Nat.totient 185 = 144 := step (p := 5) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi187 : Nat.totient 187 = 160 := step (p := 11) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
end GoldbachEnergy
