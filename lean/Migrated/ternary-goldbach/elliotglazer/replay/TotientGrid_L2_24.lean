import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_11
import TotientGrid_L1_12
import TotientGrid_L1_2
import TotientGrid_L1_3
import TotientGrid_L1_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi982 : Nat.totient 982 = 490 := step (p := 2) (m := 491) (by decide +kernel) (by decide) phi491 (by decide +kernel)
theorem phi493 : Nat.totient 493 = 448 := step (p := 17) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi497 : Nat.totient 497 = 420 := step (p := 7) (m := 71) (by decide +kernel) (by decide) phi71 (by decide +kernel)
theorem phi998 : Nat.totient 998 = 498 := step (p := 2) (m := 499) (by decide +kernel) (by decide) phi499 (by decide +kernel)
theorem phi501 : Nat.totient 501 = 332 := step (p := 3) (m := 167) (by decide +kernel) (by decide) phi167 (by decide +kernel)
theorem phi1006 : Nat.totient 1006 = 502 := step (p := 2) (m := 503) (by decide +kernel) (by decide) phi503 (by decide +kernel)
theorem phi505 : Nat.totient 505 = 400 := step (p := 5) (m := 101) (by decide +kernel) (by decide) phi101 (by decide +kernel)
theorem phi1018 : Nat.totient 1018 = 508 := step (p := 2) (m := 509) (by decide +kernel) (by decide) phi509 (by decide +kernel)
end GoldbachEnergy
