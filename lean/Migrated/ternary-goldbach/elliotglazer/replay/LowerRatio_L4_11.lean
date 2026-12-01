import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_15
import LowerRatio_L3_16
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi140 : Nat.totient 140 = 48 := step (p := 2) (m := 70) (by decide +kernel) (by decide) phi70 (by decide +kernel)
theorem phi2241 : Nat.totient 2241 = 1476 := step (p := 3) (m := 747) (by decide +kernel) (by decide) phi747 (by decide +kernel)
theorem c2242 : Covered 2242 2243 := one (i := 2242) (by rw [phi2242]; decide)
theorem phi1122 : Nat.totient 1122 = 320 := step (p := 2) (m := 561) (by decide +kernel) (by decide) phi561 (by decide +kernel)
theorem j2245x2247 : Covered 2245 2247 := join c2245 c2246
theorem c2247 : Covered 2247 2248 := one (i := 2247) (by rw [phi2247]; decide)
theorem phi2248 : Nat.totient 2248 = 1120 := step (p := 2) (m := 1124) (by decide +kernel) (by decide) phi1124 (by decide +kernel)
theorem phi375 : Nat.totient 375 = 200 := step (p := 3) (m := 125) (by decide +kernel) (by decide) phi125 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy