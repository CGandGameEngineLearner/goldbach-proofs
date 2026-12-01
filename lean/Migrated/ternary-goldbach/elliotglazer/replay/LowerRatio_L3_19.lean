import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_10
import LowerRatio_L2_21
import LowerRatio_L2_22
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi284 : Nat.totient 284 = 140 := step (p := 2) (m := 142) (by decide +kernel) (by decide) phi142 (by decide +kernel)
theorem phi2274 : Nat.totient 2274 = 756 := step (p := 2) (m := 1137) (by decide +kernel) (by decide) phi1137 (by decide +kernel)
theorem phi455 : Nat.totient 455 = 288 := step (p := 5) (m := 91) (by decide +kernel) (by decide) phi91 (by decide +kernel)
theorem phi2276 : Nat.totient 2276 = 1136 := step (p := 2) (m := 1138) (by decide +kernel) (by decide) phi1138 (by decide +kernel)
theorem phi759 : Nat.totient 759 = 440 := step (p := 3) (m := 253) (by decide +kernel) (by decide) phi253 (by decide +kernel)
theorem phi2278 : Nat.totient 2278 = 1056 := step (p := 2) (m := 1139) (by decide +kernel) (by decide) phi1139 (by decide +kernel)
theorem c2279 : Covered 2279 2280 := one (i := 2279) (by rw [phi2279]; decide)
theorem phi285 : Nat.totient 285 = 144 := step (p := 3) (m := 95) (by decide +kernel) (by decide) phi95 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy