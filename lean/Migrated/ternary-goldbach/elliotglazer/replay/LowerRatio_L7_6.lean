import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_24
import LowerRatio_L2_25
import LowerRatio_L4_15
import LowerRatio_L4_16
import LowerRatio_L4_17
import LowerRatio_L5_11
import LowerRatio_L6_8
import LowerRatio_L6_9
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem j2290x2294 : Covered 2290 2294 := join j2290x2292 j2292x2294
theorem j2294x2296 : Covered 2294 2296 := join c2294 c2295
theorem j2296x2298 : Covered 2296 2298 := join c2296 c2297
theorem j2300x2302 : Covered 2300 2302 := join c2300 c2301
theorem phi288 : Nat.totient 288 = 96 := step (p := 2) (m := 144) (by decide +kernel) (by decide) phi144 (by decide +kernel)
theorem j2310x2312 : Covered 2310 2312 := join c2310 c2311
theorem j2312x2314 : Covered 2312 2314 := join c2312 c2313
theorem c2320 : Covered 2320 2321 := one (i := 2320) (by rw [phi2320]; decide)
end LowerDenominators

end GoldbachEnergy