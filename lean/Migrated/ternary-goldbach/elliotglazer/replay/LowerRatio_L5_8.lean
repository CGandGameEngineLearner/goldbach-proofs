import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_17
import LowerRatio_L3_16
import LowerRatio_L4_10
import LowerRatio_L4_11
import LowerRatio_L4_12
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem j2238x2240 : Covered 2238 2240 := join c2238 c2239
theorem phi280 : Nat.totient 280 = 96 := step (p := 2) (m := 140) (by decide +kernel) (by decide) phi140 (by decide +kernel)
theorem c2241 : Covered 2241 2242 := one (i := 2241) (by rw [phi2241]; decide)
theorem j2242x2244 : Covered 2242 2244 := join c2242 c2243
theorem phi2244 : Nat.totient 2244 = 640 := step (p := 2) (m := 1122) (by decide +kernel) (by decide) phi1122 (by decide +kernel)
theorem c2248 : Covered 2248 2249 := one (i := 2248) (by rw [phi2248]; decide)
theorem phi1125 : Nat.totient 1125 = 600 := step (p := 3) (m := 375) (by decide +kernel) (by decide) phi375 (by decide +kernel)
theorem j2252x2254 : Covered 2252 2254 := join c2252 c2253
end LowerDenominators

end GoldbachEnergy