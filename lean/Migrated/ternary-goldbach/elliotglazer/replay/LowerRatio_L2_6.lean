import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L1_1
import LowerRatio_L1_5
import LowerRatio_L1_6
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi537 : Nat.totient 537 = 356 := step (p := 3) (m := 179) (by decide +kernel) (by decide) phi179 (by decide +kernel)
theorem phi2149 : Nat.totient 2149 = 1836 := step (p := 7) (m := 307) (by decide +kernel) (by decide) phi307 (by decide +kernel)
theorem phi215 : Nat.totient 215 = 168 := step (p := 5) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi717 : Nat.totient 717 = 476 := step (p := 3) (m := 239) (by decide +kernel) (by decide) phi239 (by decide +kernel)
theorem phi538 : Nat.totient 538 = 268 := step (p := 2) (m := 269) (by decide +kernel) (by decide) phi269 (by decide +kernel)
theorem c2153 : Covered 2153 2154 := one (i := 2153) (by rw [phi2153]; decide)
theorem phi1077 : Nat.totient 1077 = 716 := step (p := 3) (m := 359) (by decide +kernel) (by decide) phi359 (by decide +kernel)
theorem phi2155 : Nat.totient 2155 = 1720 := step (p := 5) (m := 431) (by decide +kernel) (by decide) phi431 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy