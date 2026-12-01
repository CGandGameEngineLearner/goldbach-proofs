import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_25
import LowerRatio_L3_24
import LowerRatio_L4_15
import LowerRatio_L5_11
import LowerRatio_L5_12
import LowerRatio_L5_13
import LowerRatio_L7_5
import LowerRatio_L7_6
import LowerRatio_L7_7
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem j2288x2290 : Covered 2288 2290 := join c2288 c2289
theorem j2294x2298 : Covered 2294 2298 := join j2294x2296 j2296x2298
theorem j2298x2302 : Covered 2298 2302 := join j2298x2300 j2300x2302
theorem phi576 : Nat.totient 576 = 192 := step (p := 2) (m := 288) (by decide +kernel) (by decide) phi288 (by decide +kernel)
theorem j2309x2312 : Covered 2309 2312 := join c2309 j2310x2312
theorem j2312x2316 : Covered 2312 2316 := join j2312x2314 j2314x2316
theorem j2319x2321 : Covered 2319 2321 := join c2319 c2320
theorem j2327x2331 : Covered 2327 2331 := join j2327x2329 j2329x2331
end LowerDenominators

end GoldbachEnergy