import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_2
import TotientGrid_L1_3
import TotientGrid_L1_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi626 : Nat.totient 626 = 312 := step (p := 2) (m := 313) (by decide +kernel) (by decide) phi313 (by decide +kernel)
theorem phi634 : Nat.totient 634 = 316 := step (p := 2) (m := 317) (by decide +kernel) (by decide) phi317 (by decide +kernel)
theorem phi319 : Nat.totient 319 = 280 := step (p := 11) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi321 : Nat.totient 321 = 212 := step (p := 3) (m := 107) (by decide +kernel) (by decide) phi107 (by decide +kernel)
theorem phi323 : Nat.totient 323 = 288 := step (p := 17) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi327 : Nat.totient 327 = 216 := step (p := 3) (m := 109) (by decide +kernel) (by decide) phi109 (by decide +kernel)
theorem phi329 : Nat.totient 329 = 276 := step (p := 7) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem phi662 : Nat.totient 662 = 330 := step (p := 2) (m := 331) (by decide +kernel) (by decide) phi331 (by decide +kernel)
end GoldbachEnergy
