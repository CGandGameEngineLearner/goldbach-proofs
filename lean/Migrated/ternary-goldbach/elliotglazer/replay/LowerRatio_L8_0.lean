import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_5
import LowerRatio_L3_0
import LowerRatio_L4_0
import LowerRatio_L4_2
import LowerRatio_L4_3
import LowerRatio_L5_1
import LowerRatio_L6_1
import LowerRatio_L7_0
import LowerRatio_L7_1
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem j2100x2103 : Covered 2100 2103 := join c2100 j2101x2103
theorem j2105x2107 : Covered 2105 2107 := join c2105 c2106
theorem phi2112 : Nat.totient 2112 = 640 := step (p := 2) (m := 1056) (by decide +kernel) (by decide) phi1056 (by decide +kernel)
theorem j2117x2121 : Covered 2117 2121 := join j2117x2119 j2119x2121
theorem j2124x2128 : Covered 2124 2128 := join j2124x2126 j2126x2128
theorem j2128x2131 : Covered 2128 2131 := join c2128 j2129x2131
theorem j2135x2138 : Covered 2135 2138 := join c2135 j2136x2138
theorem j2143x2145 : Covered 2143 2145 := join c2143 c2144
end LowerDenominators

end GoldbachEnergy