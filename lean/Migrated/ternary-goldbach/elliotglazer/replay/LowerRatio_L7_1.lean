import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_4
import LowerRatio_L3_5
import LowerRatio_L5_2
import LowerRatio_L6_1
import LowerRatio_L6_2
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem j2131x2135 : Covered 2131 2135 := join j2131x2133 j2133x2135
theorem j2136x2138 : Covered 2136 2138 := join c2136 c2137
theorem j2138x2142 : Covered 2138 2142 := join j2138x2140 j2140x2142
theorem c2144 : Covered 2144 2145 := one (i := 2144) (by rw [phi2144]; decide)
theorem j2145x2149 : Covered 2145 2149 := join j2145x2147 j2147x2149
theorem j2149x2153 : Covered 2149 2153 := join j2149x2151 j2151x2153
theorem j2155x2157 : Covered 2155 2157 := join c2155 c2156
theorem phi1080 : Nat.totient 1080 = 288 := step (p := 2) (m := 540) (by decide +kernel) (by decide) phi540 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy