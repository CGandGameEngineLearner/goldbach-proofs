import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_6
import LowerRatio_L3_6
import LowerRatio_L4_4
import LowerRatio_L4_5
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem c2150 : Covered 2150 2151 := one (i := 2150) (by rw [phi2150]; decide)
theorem c2152 : Covered 2152 2153 := one (i := 2152) (by rw [phi2152]; decide)
theorem j2153x2155 : Covered 2153 2155 := join c2153 c2154
theorem phi2156 : Nat.totient 2156 = 840 := step (p := 2) (m := 1078) (by decide +kernel) (by decide) phi1078 (by decide +kernel)
theorem j2158x2160 : Covered 2158 2160 := join c2158 c2159
theorem phi270 : Nat.totient 270 = 72 := step (p := 2) (m := 135) (by decide +kernel) (by decide) phi135 (by decide +kernel)
theorem j2162x2164 : Covered 2162 2164 := join c2162 c2163
theorem c2166 : Covered 2166 2167 := one (i := 2166) (by rw [phi2166]; decide)
end LowerDenominators

end GoldbachEnergy