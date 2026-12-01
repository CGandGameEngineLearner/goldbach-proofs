import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_17
import LowerRatio_L4_11
import LowerRatio_L5_7
import LowerRatio_L5_8
import LowerRatio_L6_5
import LowerRatio_L6_6
import LowerRatio_L6_7
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem j2225x2229 : Covered 2225 2229 := join j2225x2227 j2227x2229
theorem c2232 : Covered 2232 2233 := one (i := 2232) (by rw [phi2232]; decide)
theorem j2236x2240 : Covered 2236 2240 := join j2236x2238 j2238x2240
theorem phi1120 : Nat.totient 1120 = 384 := step (p := 2) (m := 560) (by decide +kernel) (by decide) phi560 (by decide +kernel)
theorem j2244x2247 : Covered 2244 2247 := join c2244 j2245x2247
theorem c2250 : Covered 2250 2251 := one (i := 2250) (by rw [phi2250]; decide)
theorem c2256 : Covered 2256 2257 := one (i := 2256) (by rw [phi2256]; decide)
theorem j2258x2261 : Covered 2258 2261 := join c2258 j2259x2261
end LowerDenominators

end GoldbachEnergy