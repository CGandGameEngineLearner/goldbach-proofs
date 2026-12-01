import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L4_6
import LowerRatio_L5_3
import LowerRatio_L6_3
import LowerRatio_L6_4
import LowerRatio_L7_1
import LowerRatio_L7_2
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem j2153x2157 : Covered 2153 2157 := join j2153x2155 j2155x2157
theorem phi2160 : Nat.totient 2160 = 576 := step (p := 2) (m := 1080) (by decide +kernel) (by decide) phi1080 (by decide +kernel)
theorem j2164x2171 : Covered 2164 2171 := join j2164x2167 j2167x2171
theorem phi2176 : Nat.totient 2176 = 1024 := step (p := 2) (m := 1088) (by decide +kernel) (by decide) phi1088 (by decide +kernel)
theorem j2178x2182 : Covered 2178 2182 := join j2178x2180 j2180x2182
theorem j2184x2186 : Covered 2184 2186 := join c2184 c2185
theorem c2187 : Covered 2187 2188 := one (i := 2187) (by rw [phi2187]; decide)
theorem j2189x2193 : Covered 2189 2193 := join j2189x2191 j2191x2193
end LowerDenominators

end GoldbachEnergy