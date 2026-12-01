import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_18
import LowerRatio_L4_12
import LowerRatio_L4_13
import LowerRatio_L4_14
import LowerRatio_L5_10
import LowerRatio_L5_9
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi2256 : Nat.totient 2256 = 736 := step (p := 2) (m := 1128) (by decide +kernel) (by decide) phi1128 (by decide +kernel)
theorem j2259x2261 : Covered 2259 2261 := join c2259 c2260
theorem j2261x2263 : Covered 2261 2263 := join c2261 c2262
theorem j2263x2265 : Covered 2263 2265 := join c2263 c2264
theorem phi1134 : Nat.totient 1134 = 324 := step (p := 2) (m := 567) (by decide +kernel) (by decide) phi567 (by decide +kernel)
theorem phi2272 : Nat.totient 2272 = 1120 := step (p := 2) (m := 1136) (by decide +kernel) (by decide) phi1136 (by decide +kernel)
theorem j2274x2276 : Covered 2274 2276 := join c2274 c2275
theorem j2276x2278 : Covered 2276 2278 := join c2276 c2277
end LowerDenominators

end GoldbachEnergy