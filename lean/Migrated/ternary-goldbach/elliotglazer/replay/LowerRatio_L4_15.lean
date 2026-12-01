import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_20
import LowerRatio_L3_21
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem c2289 : Covered 2289 2290 := one (i := 2289) (by rw [phi2289]; decide)
theorem c2290 : Covered 2290 2291 := one (i := 2290) (by rw [phi2290]; decide)
theorem phi2292 : Nat.totient 2292 = 760 := step (p := 2) (m := 1146) (by decide +kernel) (by decide) phi1146 (by decide +kernel)
theorem c2294 : Covered 2294 2295 := one (i := 2294) (by rw [phi2294]; decide)
theorem phi765 : Nat.totient 765 = 384 := step (p := 3) (m := 255) (by decide +kernel) (by decide) phi255 (by decide +kernel)
theorem phi1148 : Nat.totient 1148 = 480 := step (p := 2) (m := 574) (by decide +kernel) (by decide) phi574 (by decide +kernel)
theorem c2298 : Covered 2298 2299 := one (i := 2298) (by rw [phi2298]; decide)
theorem c2299 : Covered 2299 2300 := one (i := 2299) (by rw [phi2299]; decide)
end LowerDenominators

end GoldbachEnergy