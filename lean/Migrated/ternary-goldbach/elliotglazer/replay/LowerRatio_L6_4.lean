import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_12
import LowerRatio_L3_9
import LowerRatio_L5_5
import LowerRatio_L5_6
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi729 : Nat.totient 729 = 486 := step (p := 3) (m := 243) (by decide +kernel) (by decide) phi243 (by decide +kernel)
theorem j2189x2191 : Covered 2189 2191 := join c2189 c2190
theorem c2192 : Covered 2192 2193 := one (i := 2192) (by rw [phi2192]; decide)
theorem c2196 : Covered 2196 2197 := one (i := 2196) (by rw [phi2196]; decide)
theorem phi2200 : Nat.totient 2200 = 800 := step (p := 2) (m := 1100) (by decide +kernel) (by decide) phi1100 (by decide +kernel)
theorem j2203x2205 : Covered 2203 2205 := join c2203 c2204
theorem c2205 : Covered 2205 2206 := one (i := 2205) (by rw [phi2205]; decide)
theorem phi1104 : Nat.totient 1104 = 352 := step (p := 2) (m := 552) (by decide +kernel) (by decide) phi552 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy