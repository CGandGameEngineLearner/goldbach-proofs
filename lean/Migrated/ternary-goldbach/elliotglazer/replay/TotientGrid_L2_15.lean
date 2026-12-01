import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_2
import TotientGrid_L1_3
import TotientGrid_L1_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi295 : Nat.totient 295 = 232 := step (p := 5) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem phi299 : Nat.totient 299 = 264 := step (p := 13) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi301 : Nat.totient 301 = 252 := step (p := 7) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi303 : Nat.totient 303 = 200 := step (p := 3) (m := 101) (by decide +kernel) (by decide) phi101 (by decide +kernel)
theorem phi305 : Nat.totient 305 = 240 := step (p := 5) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
theorem phi614 : Nat.totient 614 = 306 := step (p := 2) (m := 307) (by decide +kernel) (by decide) phi307 (by decide +kernel)
theorem phi309 : Nat.totient 309 = 204 := step (p := 3) (m := 103) (by decide +kernel) (by decide) phi103 (by decide +kernel)
theorem phi622 : Nat.totient 622 = 310 := step (p := 2) (m := 311) (by decide +kernel) (by decide) phi311 (by decide +kernel)
end GoldbachEnergy
