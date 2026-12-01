import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L1_13
import LowerRatio_L1_5
import LowerRatio_L1_7
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi2245 : Nat.totient 2245 = 1792 := step (p := 5) (m := 449) (by decide +kernel) (by decide) phi449 (by decide +kernel)
theorem phi2246 : Nat.totient 2246 = 1122 := step (p := 2) (m := 1123) (by decide +kernel) (by decide) phi1123 (by decide +kernel)
theorem phi749 : Nat.totient 749 = 636 := step (p := 7) (m := 107) (by decide +kernel) (by decide) phi107 (by decide +kernel)
theorem phi562 : Nat.totient 562 = 280 := step (p := 2) (m := 281) (by decide +kernel) (by decide) phi281 (by decide +kernel)
theorem phi2249 : Nat.totient 2249 = 2064 := step (p := 13) (m := 173) (by decide +kernel) (by decide) phi173 (by decide +kernel)
theorem phi25 : Nat.totient 25 = 20 := step (p := 5) (m := 5) (by decide +kernel) (by decide) phi5 (by decide +kernel)
theorem c2251 : Covered 2251 2252 := one (i := 2251) (by rw [phi2251]; decide)
theorem phi1126 : Nat.totient 1126 = 562 := step (p := 2) (m := 563) (by decide +kernel) (by decide) phi563 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy