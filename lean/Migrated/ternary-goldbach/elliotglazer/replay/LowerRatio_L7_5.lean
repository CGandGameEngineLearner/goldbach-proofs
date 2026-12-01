import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_21
import LowerRatio_L5_10
import LowerRatio_L6_7
import LowerRatio_L6_8
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem j2261x2265 : Covered 2261 2265 := join j2261x2263 j2263x2265
theorem phi2268 : Nat.totient 2268 = 648 := step (p := 2) (m := 1134) (by decide +kernel) (by decide) phi1134 (by decide +kernel)
theorem c2272 : Covered 2272 2273 := one (i := 2272) (by rw [phi2272]; decide)
theorem j2273x2276 : Covered 2273 2276 := join c2273 j2274x2276
theorem j2276x2280 : Covered 2276 2280 := join j2276x2278 j2278x2280
theorem c2280 : Covered 2280 2281 := one (i := 2280) (by rw [phi2280]; decide)
theorem j2283x2287 : Covered 2283 2287 := join j2283x2285 j2285x2287
theorem c2288 : Covered 2288 2289 := one (i := 2288) (by rw [phi2288]; decide)
end LowerDenominators

end GoldbachEnergy