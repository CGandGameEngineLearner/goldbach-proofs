import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_5
import LowerRatio_L3_6
import LowerRatio_L3_7
import LowerRatio_L4_3
import LowerRatio_L4_4
import LowerRatio_L5_2
import LowerRatio_L5_3
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem j2145x2147 : Covered 2145 2147 := join c2145 c2146
theorem j2147x2149 : Covered 2147 2149 := join c2147 c2148
theorem j2149x2151 : Covered 2149 2151 := join c2149 c2150
theorem j2151x2153 : Covered 2151 2153 := join c2151 c2152
theorem c2156 : Covered 2156 2157 := one (i := 2156) (by rw [phi2156]; decide)
theorem j2157x2160 : Covered 2157 2160 := join c2157 j2158x2160
theorem phi540 : Nat.totient 540 = 144 := step (p := 2) (m := 270) (by decide +kernel) (by decide) phi270 (by decide +kernel)
theorem j2165x2167 : Covered 2165 2167 := join c2165 c2166
end LowerDenominators

end GoldbachEnergy