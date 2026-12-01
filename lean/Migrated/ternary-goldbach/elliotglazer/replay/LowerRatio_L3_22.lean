import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_10
import LowerRatio_L2_24
import LowerRatio_L2_25
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi2301 : Nat.totient 2301 = 1392 := step (p := 3) (m := 767) (by decide +kernel) (by decide) phi767 (by decide +kernel)
theorem c2302 : Covered 2302 2303 := one (i := 2302) (by rw [phi2302]; decide)
theorem phi2303 : Nat.totient 2303 = 1932 := step (p := 7) (m := 329) (by decide +kernel) (by decide) phi329 (by decide +kernel)
theorem phi18 : Nat.totient 18 = 6 := step (p := 2) (m := 9) (by decide +kernel) (by decide) phi9 (by decide +kernel)
theorem c2305 : Covered 2305 2306 := one (i := 2305) (by rw [phi2305]; decide)
theorem c2306 : Covered 2306 2307 := one (i := 2306) (by rw [phi2306]; decide)
theorem c2307 : Covered 2307 2308 := one (i := 2307) (by rw [phi2307]; decide)
theorem phi2308 : Nat.totient 2308 = 1152 := step (p := 2) (m := 1154) (by decide +kernel) (by decide) phi1154 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy