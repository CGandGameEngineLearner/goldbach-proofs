import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_3
import LowerRatio_L2_5
import LowerRatio_L4_2
import LowerRatio_L5_1
import LowerRatio_L5_2
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi2128 : Nat.totient 2128 = 864 := step (p := 2) (m := 1064) (by decide +kernel) (by decide) phi1064 (by decide +kernel)
theorem j2129x2131 : Covered 2129 2131 := join c2129 c2130
theorem j2131x2133 : Covered 2131 2133 := join c2131 c2132
theorem j2133x2135 : Covered 2133 2135 := join c2133 c2134
theorem c2136 : Covered 2136 2137 := one (i := 2136) (by rw [phi2136]; decide)
theorem j2140x2142 : Covered 2140 2142 := join c2140 c2141
theorem c2142 : Covered 2142 2143 := one (i := 2142) (by rw [phi2142]; decide)
theorem phi2144 : Nat.totient 2144 = 1056 := step (p := 2) (m := 1072) (by decide +kernel) (by decide) phi1072 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy