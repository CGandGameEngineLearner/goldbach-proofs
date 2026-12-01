import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_14
import LowerRatio_L2_15
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem c2217 : Covered 2217 2218 := one (i := 2217) (by rw [phi2217]; decide)
theorem c2218 : Covered 2218 2219 := one (i := 2218) (by rw [phi2218]; decide)
theorem c2219 : Covered 2219 2220 := one (i := 2219) (by rw [phi2219]; decide)
theorem phi555 : Nat.totient 555 = 288 := step (p := 3) (m := 185) (by decide +kernel) (by decide) phi185 (by decide +kernel)
theorem phi2222 : Nat.totient 2222 = 1000 := step (p := 2) (m := 1111) (by decide +kernel) (by decide) phi1111 (by decide +kernel)
theorem phi741 : Nat.totient 741 = 432 := step (p := 3) (m := 247) (by decide +kernel) (by decide) phi247 (by decide +kernel)
theorem phi556 : Nat.totient 556 = 276 := step (p := 2) (m := 278) (by decide +kernel) (by decide) phi278 (by decide +kernel)
theorem phi2225 : Nat.totient 2225 = 1760 := step (p := 5) (m := 445) (by decide +kernel) (by decide) phi445 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy