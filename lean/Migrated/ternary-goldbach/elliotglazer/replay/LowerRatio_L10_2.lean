import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L6_9
import LowerRatio_L7_6
import LowerRatio_L8_3
import LowerRatio_L9_2
import LowerRatio_L9_3
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem j2273x2287 : Covered 2273 2287 := join j2273x2280 j2280x2287
theorem j2287x2294 : Covered 2287 2294 := join j2287x2290 j2290x2294
theorem phi2304 : Nat.totient 2304 = 768 := step (p := 2) (m := 1152) (by decide +kernel) (by decide) phi1152 (by decide +kernel)
theorem j2316x2323 : Covered 2316 2323 := join j2316x2319 j2319x2323
end LowerDenominators

end GoldbachEnergy