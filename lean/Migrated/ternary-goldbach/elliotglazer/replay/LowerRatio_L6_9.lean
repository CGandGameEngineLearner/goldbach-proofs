import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_24
import LowerRatio_L4_16
import LowerRatio_L5_12
import LowerRatio_L5_13
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem j2305x2309 : Covered 2305 2309 := join j2305x2307 j2307x2309
theorem c2310 : Covered 2310 2311 := one (i := 2310) (by rw [phi2310]; decide)
theorem c2312 : Covered 2312 2313 := one (i := 2312) (by rw [phi2312]; decide)
theorem j2316x2319 : Covered 2316 2319 := join c2316 j2317x2319
theorem phi2320 : Nat.totient 2320 = 896 := step (p := 2) (m := 1160) (by decide +kernel) (by decide) phi1160 (by decide +kernel)
theorem c2322 : Covered 2322 2323 := one (i := 2322) (by rw [phi2322]; decide)
theorem j2323x2325 : Covered 2323 2325 := join c2323 c2324
theorem j2325x2327 : Covered 2325 2327 := join c2325 c2326
end LowerDenominators

end GoldbachEnergy