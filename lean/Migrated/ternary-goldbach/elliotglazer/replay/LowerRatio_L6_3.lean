import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_7
import LowerRatio_L3_8
import LowerRatio_L4_5
import LowerRatio_L5_4
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem j2167x2169 : Covered 2167 2169 := join c2167 c2168
theorem j2169x2171 : Covered 2169 2171 := join c2169 c2170
theorem j2172x2174 : Covered 2172 2174 := join c2172 c2173
theorem j2174x2176 : Covered 2174 2176 := join c2174 c2175
theorem phi544 : Nat.totient 544 = 256 := step (p := 2) (m := 272) (by decide +kernel) (by decide) phi272 (by decide +kernel)
theorem c2178 : Covered 2178 2179 := one (i := 2178) (by rw [phi2178]; decide)
theorem j2180x2182 : Covered 2180 2182 := join c2180 c2181
theorem phi2184 : Nat.totient 2184 = 576 := step (p := 2) (m := 1092) (by decide +kernel) (by decide) phi1092 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy