import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_18
import LowerRatio_L3_19
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi2264 : Nat.totient 2264 = 1128 := step (p := 2) (m := 1132) (by decide +kernel) (by decide) phi1132 (by decide +kernel)
theorem c2265 : Covered 2265 2266 := one (i := 2265) (by rw [phi2265]; decide)
theorem c2266 : Covered 2266 2267 := one (i := 2266) (by rw [phi2266]; decide)
theorem phi189 : Nat.totient 189 = 108 := step (p := 3) (m := 63) (by decide +kernel) (by decide) phi63 (by decide +kernel)
theorem c2270 : Covered 2270 2271 := one (i := 2270) (by rw [phi2270]; decide)
theorem phi568 : Nat.totient 568 = 280 := step (p := 2) (m := 284) (by decide +kernel) (by decide) phi284 (by decide +kernel)
theorem c2274 : Covered 2274 2275 := one (i := 2274) (by rw [phi2274]; decide)
theorem phi2275 : Nat.totient 2275 = 1440 := step (p := 5) (m := 455) (by decide +kernel) (by decide) phi455 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy