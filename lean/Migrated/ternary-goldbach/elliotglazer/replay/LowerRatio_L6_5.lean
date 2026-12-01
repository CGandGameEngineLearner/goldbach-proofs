import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_12
import LowerRatio_L3_13
import LowerRatio_L3_14
import LowerRatio_L4_8
import LowerRatio_L4_9
import LowerRatio_L5_6
import LowerRatio_L5_7
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem j2209x2211 : Covered 2209 2211 := join c2209 c2210
theorem j2211x2213 : Covered 2211 2213 := join c2211 c2212
theorem c2214 : Covered 2214 2215 := one (i := 2214) (by rw [phi2214]; decide)
theorem j2216x2218 : Covered 2216 2218 := join c2216 c2217
theorem c2220 : Covered 2220 2221 := one (i := 2220) (by rw [phi2220]; decide)
theorem c2224 : Covered 2224 2225 := one (i := 2224) (by rw [phi2224]; decide)
theorem j2225x2227 : Covered 2225 2227 := join c2225 c2226
theorem j2229x2232 : Covered 2229 2232 := join c2229 j2230x2232
end LowerDenominators

end GoldbachEnergy