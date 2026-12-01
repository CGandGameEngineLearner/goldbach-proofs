import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_21
import LowerRatio_L4_12
import LowerRatio_L4_13
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem c2254 : Covered 2254 2255 := one (i := 2254) (by rw [phi2254]; decide)
theorem phi1128 : Nat.totient 1128 = 368 := step (p := 2) (m := 564) (by decide +kernel) (by decide) phi564 (by decide +kernel)
theorem c2260 : Covered 2260 2261 := one (i := 2260) (by rw [phi2260]; decide)
theorem c2262 : Covered 2262 2263 := one (i := 2262) (by rw [phi2262]; decide)
theorem c2264 : Covered 2264 2265 := one (i := 2264) (by rw [phi2264]; decide)
theorem j2265x2267 : Covered 2265 2267 := join c2265 c2266
theorem phi567 : Nat.totient 567 = 324 := step (p := 3) (m := 189) (by decide +kernel) (by decide) phi189 (by decide +kernel)
theorem j2269x2271 : Covered 2269 2271 := join c2269 c2270
end LowerDenominators

end GoldbachEnergy