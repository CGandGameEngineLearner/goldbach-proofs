import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_14
import LowerRatio_L2_15
import LowerRatio_L3_11
import LowerRatio_L3_12
import LowerRatio_L4_7
import LowerRatio_L5_7
import LowerRatio_L6_4
import LowerRatio_L6_5
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem j2196x2198 : Covered 2196 2198 := join c2196 c2197
theorem c2200 : Covered 2200 2201 := one (i := 2200) (by rw [phi2200]; decide)
theorem j2205x2207 : Covered 2205 2207 := join c2205 c2206
theorem phi2208 : Nat.totient 2208 = 704 := step (p := 2) (m := 1104) (by decide +kernel) (by decide) phi1104 (by decide +kernel)
theorem j2213x2215 : Covered 2213 2215 := join c2213 c2214
theorem j2215x2218 : Covered 2215 2218 := join c2215 j2216x2218
theorem j2220x2222 : Covered 2220 2222 := join c2220 c2221
theorem j2223x2225 : Covered 2223 2225 := join c2223 c2224
end LowerDenominators

end GoldbachEnergy