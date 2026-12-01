import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L5_1
import LowerRatio_L6_0
import LowerRatio_L6_1
import LowerRatio_L7_0
import LowerRatio_L7_1
import LowerRatio_L8_0
import LowerRatio_L8_1
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem j2103x2107 : Covered 2103 2107 := join j2103x2105 j2105x2107
theorem c2112 : Covered 2112 2113 := one (i := 2112) (by rw [phi2112]; decide)
theorem j2114x2121 : Covered 2114 2121 := join j2114x2117 j2117x2121
theorem j2121x2128 : Covered 2121 2128 := join j2121x2124 j2124x2128
theorem j2128x2135 : Covered 2128 2135 := join j2128x2131 j2131x2135
theorem j2135x2142 : Covered 2135 2142 := join j2135x2138 j2138x2142
theorem j2142x2145 : Covered 2142 2145 := join c2142 j2143x2145
theorem j2149x2157 : Covered 2149 2157 := join j2149x2153 j2153x2157
end LowerDenominators

end GoldbachEnergy