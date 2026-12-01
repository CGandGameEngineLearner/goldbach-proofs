import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_18
import LowerRatio_L2_19
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem c2245 : Covered 2245 2246 := one (i := 2245) (by rw [phi2245]; decide)
theorem c2246 : Covered 2246 2247 := one (i := 2246) (by rw [phi2246]; decide)
theorem phi2247 : Nat.totient 2247 = 1272 := step (p := 3) (m := 749) (by decide +kernel) (by decide) phi749 (by decide +kernel)
theorem phi1124 : Nat.totient 1124 = 560 := step (p := 2) (m := 562) (by decide +kernel) (by decide) phi562 (by decide +kernel)
theorem c2249 : Covered 2249 2250 := one (i := 2249) (by rw [phi2249]; decide)
theorem phi125 : Nat.totient 125 = 100 := step (p := 5) (m := 25) (by decide +kernel) (by decide) phi25 (by decide +kernel)
theorem phi2252 : Nat.totient 2252 = 1124 := step (p := 2) (m := 1126) (by decide +kernel) (by decide) phi1126 (by decide +kernel)
theorem c2253 : Covered 2253 2254 := one (i := 2253) (by rw [phi2253]; decide)
end LowerDenominators

end GoldbachEnergy