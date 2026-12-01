import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_13
import LowerRatio_L4_6
import LowerRatio_L4_7
import LowerRatio_L5_5
import LowerRatio_L7_3
import LowerRatio_L8_1
import LowerRatio_L8_2
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem c2160 : Covered 2160 2161 := one (i := 2160) (by rw [phi2160]; decide)
theorem c2176 : Covered 2176 2177 := one (i := 2176) (by rw [phi2176]; decide)
theorem j2182x2186 : Covered 2182 2186 := join j2182x2184 j2184x2186
theorem j2187x2189 : Covered 2187 2189 := join c2187 c2188
theorem j2193x2200 : Covered 2193 2200 := join j2193x2196 j2196x2200
theorem j2200x2207 : Covered 2200 2207 := join j2200x2203 j2203x2207
theorem j2207x2209 : Covered 2207 2209 := join c2207 c2208
theorem j2215x2222 : Covered 2215 2222 := join j2215x2218 j2218x2222
end LowerDenominators

end GoldbachEnergy