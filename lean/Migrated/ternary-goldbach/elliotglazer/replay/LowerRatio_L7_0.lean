import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_2
import LowerRatio_L4_0
import LowerRatio_L4_1
import LowerRatio_L5_1
import LowerRatio_L6_0
import LowerRatio_L6_1
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem c2100 : Covered 2100 2101 := one (i := 2100) (by rw [phi2100]; decide)
theorem c2106 : Covered 2106 2107 := one (i := 2106) (by rw [phi2106]; decide)
theorem j2107x2110 : Covered 2107 2110 := join c2107 j2108x2110
theorem phi1056 : Nat.totient 1056 = 320 := step (p := 2) (m := 528) (by decide +kernel) (by decide) phi528 (by decide +kernel)
theorem j2114x2117 : Covered 2114 2117 := join c2114 j2115x2117
theorem j2119x2121 : Covered 2119 2121 := join c2119 c2120
theorem j2124x2126 : Covered 2124 2126 := join c2124 c2125
theorem c2128 : Covered 2128 2129 := one (i := 2128) (by rw [phi2128]; decide)
end LowerDenominators

end GoldbachEnergy