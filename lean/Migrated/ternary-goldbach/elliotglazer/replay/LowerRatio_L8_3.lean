import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_16
import LowerRatio_L3_17
import LowerRatio_L3_18
import LowerRatio_L5_10
import LowerRatio_L7_4
import LowerRatio_L7_5
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi2240 : Nat.totient 2240 = 768 := step (p := 2) (m := 1120) (by decide +kernel) (by decide) phi1120 (by decide +kernel)
theorem j2249x2251 : Covered 2249 2251 := join c2249 c2250
theorem j2256x2258 : Covered 2256 2258 := join c2256 c2257
theorem j2258x2265 : Covered 2258 2265 := join j2258x2261 j2261x2265
theorem c2268 : Covered 2268 2269 := one (i := 2268) (by rw [phi2268]; decide)
theorem j2271x2273 : Covered 2271 2273 := join c2271 c2272
theorem j2273x2280 : Covered 2273 2280 := join j2273x2276 j2276x2280
theorem j2280x2283 : Covered 2280 2283 := join c2280 j2281x2283
end LowerDenominators

end GoldbachEnergy