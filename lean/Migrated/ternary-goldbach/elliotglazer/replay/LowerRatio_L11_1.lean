import Budget
import LowerRatio_L0_0
import LowerRatio_L10_1
import LowerRatio_L10_2
import LowerRatio_L1_0
import LowerRatio_L9_2
import LowerRatio_L9_3
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem j2265x2273 : Covered 2265 2273 := join j2265x2269 j2269x2273
theorem j2287x2302 : Covered 2287 2302 := join j2287x2294 j2294x2302
theorem c2304 : Covered 2304 2305 := one (i := 2304) (by rw [phi2304]; decide)
theorem j2316x2331 : Covered 2316 2331 := join j2316x2323 j2323x2331
end LowerDenominators

end GoldbachEnergy