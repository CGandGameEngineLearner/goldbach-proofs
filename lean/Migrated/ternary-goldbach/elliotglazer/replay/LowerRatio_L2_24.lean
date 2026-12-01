import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L1_16
import LowerRatio_L1_2
import LowerRatio_L1_3
import LowerRatio_L1_4
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi287 : Nat.totient 287 = 240 := step (p := 7) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem c2297 : Covered 2297 2298 := one (i := 2297) (by rw [phi2297]; decide)
theorem phi1149 : Nat.totient 1149 = 764 := step (p := 3) (m := 383) (by decide +kernel) (by decide) phi383 (by decide +kernel)
theorem phi209 : Nat.totient 209 = 180 := step (p := 11) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi115 : Nat.totient 115 = 88 := step (p := 5) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi767 : Nat.totient 767 = 696 := step (p := 13) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem phi2302 : Nat.totient 2302 = 1150 := step (p := 2) (m := 1151) (by decide +kernel) (by decide) phi1151 (by decide +kernel)
theorem phi329 : Nat.totient 329 = 276 := step (p := 7) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy