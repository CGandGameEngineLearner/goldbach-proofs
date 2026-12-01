import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_12
import LowerRatio_L3_13
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi1107 : Nat.totient 1107 = 720 := step (p := 3) (m := 369) (by decide +kernel) (by decide) phi369 (by decide +kernel)
theorem phi2216 : Nat.totient 2216 = 1104 := step (p := 2) (m := 1108) (by decide +kernel) (by decide) phi1108 (by decide +kernel)
theorem j2218x2220 : Covered 2218 2220 := join c2218 c2219
theorem phi1110 : Nat.totient 1110 = 288 := step (p := 2) (m := 555) (by decide +kernel) (by decide) phi555 (by decide +kernel)
theorem c2222 : Covered 2222 2223 := one (i := 2222) (by rw [phi2222]; decide)
theorem phi2223 : Nat.totient 2223 = 1296 := step (p := 3) (m := 741) (by decide +kernel) (by decide) phi741 (by decide +kernel)
theorem phi1112 : Nat.totient 1112 = 552 := step (p := 2) (m := 556) (by decide +kernel) (by decide) phi556 (by decide +kernel)
theorem c2225 : Covered 2225 2226 := one (i := 2225) (by rw [phi2225]; decide)
end LowerDenominators

end GoldbachEnergy