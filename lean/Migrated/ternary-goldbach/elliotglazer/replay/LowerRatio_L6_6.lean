import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_17
import LowerRatio_L2_18
import LowerRatio_L4_11
import LowerRatio_L4_12
import LowerRatio_L5_7
import LowerRatio_L5_8
import LowerRatio_L5_9
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi2232 : Nat.totient 2232 = 720 := step (p := 2) (m := 1116) (by decide +kernel) (by decide) phi1116 (by decide +kernel)
theorem j2236x2238 : Covered 2236 2238 := join c2236 c2237
theorem phi560 : Nat.totient 560 = 192 := step (p := 2) (m := 280) (by decide +kernel) (by decide) phi280 (by decide +kernel)
theorem c2244 : Covered 2244 2245 := one (i := 2244) (by rw [phi2244]; decide)
theorem j2247x2249 : Covered 2247 2249 := join c2247 c2248
theorem phi2250 : Nat.totient 2250 = 600 := step (p := 2) (m := 1125) (by decide +kernel) (by decide) phi1125 (by decide +kernel)
theorem j2251x2254 : Covered 2251 2254 := join c2251 j2252x2254
theorem j2254x2256 : Covered 2254 2256 := join c2254 c2255
end LowerDenominators

end GoldbachEnergy