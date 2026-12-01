import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_22
import LowerRatio_L3_19
import LowerRatio_L3_20
import LowerRatio_L4_13
import LowerRatio_L4_14
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi1136 : Nat.totient 1136 = 560 := step (p := 2) (m := 568) (by decide +kernel) (by decide) phi568 (by decide +kernel)
theorem c2275 : Covered 2275 2276 := one (i := 2275) (by rw [phi2275]; decide)
theorem c2277 : Covered 2277 2278 := one (i := 2277) (by rw [phi2277]; decide)
theorem j2278x2280 : Covered 2278 2280 := join c2278 c2279
theorem phi1140 : Nat.totient 1140 = 288 := step (p := 2) (m := 570) (by decide +kernel) (by decide) phi570 (by decide +kernel)
theorem j2281x2283 : Covered 2281 2283 := join c2281 c2282
theorem j2283x2285 : Covered 2283 2285 := join c2283 c2284
theorem c2286 : Covered 2286 2287 := one (i := 2286) (by rw [phi2286]; decide)
end LowerDenominators

end GoldbachEnergy