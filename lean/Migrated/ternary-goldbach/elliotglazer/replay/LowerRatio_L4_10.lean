import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_14
import LowerRatio_L3_15
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi2226 : Nat.totient 2226 = 624 := step (p := 2) (m := 1113) (by decide +kernel) (by decide) phi1113 (by decide +kernel)
theorem c2228 : Covered 2228 2229 := one (i := 2228) (by rw [phi2228]; decide)
theorem c2230 : Covered 2230 2231 := one (i := 2230) (by rw [phi2230]; decide)
theorem phi558 : Nat.totient 558 = 180 := step (p := 2) (m := 279) (by decide +kernel) (by decide) phi279 (by decide +kernel)
theorem c2233 : Covered 2233 2234 := one (i := 2233) (by rw [phi2233]; decide)
theorem c2235 : Covered 2235 2236 := one (i := 2235) (by rw [phi2235]; decide)
theorem phi2236 : Nat.totient 2236 = 1008 := step (p := 2) (m := 1118) (by decide +kernel) (by decide) phi1118 (by decide +kernel)
theorem c2238 : Covered 2238 2239 := one (i := 2238) (by rw [phi2238]; decide)
end LowerDenominators

end GoldbachEnergy