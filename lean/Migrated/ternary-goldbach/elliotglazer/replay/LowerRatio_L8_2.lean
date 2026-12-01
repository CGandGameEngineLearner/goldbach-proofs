import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L4_10
import LowerRatio_L4_9
import LowerRatio_L5_5
import LowerRatio_L6_4
import LowerRatio_L6_5
import LowerRatio_L7_3
import LowerRatio_L7_4
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem j2196x2200 : Covered 2196 2200 := join j2196x2198 j2198x2200
theorem j2200x2203 : Covered 2200 2203 := join c2200 j2201x2203
theorem j2203x2207 : Covered 2203 2207 := join j2203x2205 j2205x2207
theorem c2208 : Covered 2208 2209 := one (i := 2208) (by rw [phi2208]; decide)
theorem j2211x2215 : Covered 2211 2215 := join j2211x2213 j2213x2215
theorem j2218x2222 : Covered 2218 2222 := join j2218x2220 j2220x2222
theorem j2222x2225 : Covered 2222 2225 := join c2222 j2223x2225
theorem j2232x2234 : Covered 2232 2234 := join c2232 c2233
end LowerDenominators

end GoldbachEnergy