import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_19
import LowerRatio_L2_20
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi1127 : Nat.totient 1127 = 924 := step (p := 7) (m := 161) (by decide +kernel) (by decide) phi161 (by decide +kernel)
theorem phi2255 : Nat.totient 2255 = 1600 := step (p := 5) (m := 451) (by decide +kernel) (by decide) phi451 (by decide +kernel)
theorem phi282 : Nat.totient 282 = 92 := step (p := 2) (m := 141) (by decide +kernel) (by decide) phi141 (by decide +kernel)
theorem c2257 : Covered 2257 2258 := one (i := 2257) (by rw [phi2257]; decide)
theorem c2258 : Covered 2258 2259 := one (i := 2258) (by rw [phi2258]; decide)
theorem phi2259 : Nat.totient 2259 = 1500 := step (p := 3) (m := 753) (by decide +kernel) (by decide) phi753 (by decide +kernel)
theorem phi1130 : Nat.totient 1130 = 448 := step (p := 2) (m := 565) (by decide +kernel) (by decide) phi565 (by decide +kernel)
theorem phi2261 : Nat.totient 2261 = 1728 := step (p := 7) (m := 323) (by decide +kernel) (by decide) phi323 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy