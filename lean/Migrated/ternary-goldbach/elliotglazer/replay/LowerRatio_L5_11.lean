import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_21
import LowerRatio_L4_14
import LowerRatio_L4_15
import LowerRatio_L4_16
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi1144 : Nat.totient 1144 = 480 := step (p := 2) (m := 572) (by decide +kernel) (by decide) phi572 (by decide +kernel)
theorem j2290x2292 : Covered 2290 2292 := join c2290 c2291
theorem c2292 : Covered 2292 2293 := one (i := 2292) (by rw [phi2292]; decide)
theorem phi2295 : Nat.totient 2295 = 1152 := step (p := 3) (m := 765) (by decide +kernel) (by decide) phi765 (by decide +kernel)
theorem phi2296 : Nat.totient 2296 = 960 := step (p := 2) (m := 1148) (by decide +kernel) (by decide) phi1148 (by decide +kernel)
theorem j2298x2300 : Covered 2298 2300 := join c2298 c2299
theorem phi2300 : Nat.totient 2300 = 880 := step (p := 2) (m := 1150) (by decide +kernel) (by decide) phi1150 (by decide +kernel)
theorem phi72 : Nat.totient 72 = 24 := step (p := 2) (m := 36) (by decide +kernel) (by decide) phi36 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy