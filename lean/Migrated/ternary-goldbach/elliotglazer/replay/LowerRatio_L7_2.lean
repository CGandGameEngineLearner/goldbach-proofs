import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_9
import LowerRatio_L3_10
import LowerRatio_L3_7
import LowerRatio_L4_5
import LowerRatio_L6_2
import LowerRatio_L6_3
import LowerRatio_L6_4
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem j2164x2167 : Covered 2164 2167 := join c2164 j2165x2167
theorem j2167x2171 : Covered 2167 2171 := join j2167x2169 j2169x2171
theorem j2171x2174 : Covered 2171 2174 := join c2171 j2172x2174
theorem phi1088 : Nat.totient 1088 = 512 := step (p := 2) (m := 544) (by decide +kernel) (by decide) phi544 (by decide +kernel)
theorem j2178x2180 : Covered 2178 2180 := join c2178 c2179
theorem c2184 : Covered 2184 2185 := one (i := 2184) (by rw [phi2184]; decide)
theorem phi2187 : Nat.totient 2187 = 1458 := step (p := 3) (m := 729) (by decide +kernel) (by decide) phi729 (by decide +kernel)
theorem j2191x2193 : Covered 2191 2193 := join c2191 c2192
end LowerDenominators

end GoldbachEnergy