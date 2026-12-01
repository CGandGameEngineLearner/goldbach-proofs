import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_1
import LowerRatio_L4_1
import LowerRatio_L4_2
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem j2117x2119 : Covered 2117 2119 := join c2117 c2118
theorem phi2120 : Nat.totient 2120 = 832 := step (p := 2) (m := 1060) (by decide +kernel) (by decide) phi1060 (by decide +kernel)
theorem j2121x2124 : Covered 2121 2124 := join c2121 j2122x2124
theorem phi2124 : Nat.totient 2124 = 696 := step (p := 2) (m := 1062) (by decide +kernel) (by decide) phi1062 (by decide +kernel)
theorem c2125 : Covered 2125 2126 := one (i := 2125) (by rw [phi2125]; decide)
theorem phi1064 : Nat.totient 1064 = 432 := step (p := 2) (m := 532) (by decide +kernel) (by decide) phi532 (by decide +kernel)
theorem c2130 : Covered 2130 2131 := one (i := 2130) (by rw [phi2130]; decide)
theorem c2132 : Covered 2132 2133 := one (i := 2132) (by rw [phi2132]; decide)
end LowerDenominators

end GoldbachEnergy