import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_2
import TotientGrid_L1_3
import TotientGrid_L1_6
import TotientGrid_L1_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi502 : Nat.totient 502 = 250 := step (p := 2) (m := 251) (by decide +kernel) (by decide) phi251 (by decide +kernel)
theorem phi253 : Nat.totient 253 = 220 := step (p := 11) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi514 : Nat.totient 514 = 256 := step (p := 2) (m := 257) (by decide +kernel) (by decide) phi257 (by decide +kernel)
theorem phi259 : Nat.totient 259 = 216 := step (p := 7) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi526 : Nat.totient 526 = 262 := step (p := 2) (m := 263) (by decide +kernel) (by decide) phi263 (by decide +kernel)
theorem phi265 : Nat.totient 265 = 208 := step (p := 5) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem phi267 : Nat.totient 267 = 176 := step (p := 3) (m := 89) (by decide +kernel) (by decide) phi89 (by decide +kernel)
theorem phi538 : Nat.totient 538 = 268 := step (p := 2) (m := 269) (by decide +kernel) (by decide) phi269 (by decide +kernel)
end GoldbachEnergy
