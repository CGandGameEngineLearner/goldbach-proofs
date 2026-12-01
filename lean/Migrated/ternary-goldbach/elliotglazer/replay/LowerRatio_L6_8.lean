import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_23
import LowerRatio_L3_20
import LowerRatio_L5_10
import LowerRatio_L5_11
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi2280 : Nat.totient 2280 = 576 := step (p := 2) (m := 1140) (by decide +kernel) (by decide) phi1140 (by decide +kernel)
theorem j2285x2287 : Covered 2285 2287 := join c2285 c2286
theorem phi2288 : Nat.totient 2288 = 960 := step (p := 2) (m := 1144) (by decide +kernel) (by decide) phi1144 (by decide +kernel)
theorem j2292x2294 : Covered 2292 2294 := join c2292 c2293
theorem c2295 : Covered 2295 2296 := one (i := 2295) (by rw [phi2295]; decide)
theorem c2296 : Covered 2296 2297 := one (i := 2296) (by rw [phi2296]; decide)
theorem c2300 : Covered 2300 2301 := one (i := 2300) (by rw [phi2300]; decide)
theorem phi144 : Nat.totient 144 = 48 := step (p := 2) (m := 72) (by decide +kernel) (by decide) phi72 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy