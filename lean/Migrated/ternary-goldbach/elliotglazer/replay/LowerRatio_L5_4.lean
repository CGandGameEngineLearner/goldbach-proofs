import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L4_5
import LowerRatio_L4_6
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem c2168 : Covered 2168 2169 := one (i := 2168) (by rw [phi2168]; decide)
theorem c2170 : Covered 2170 2171 := one (i := 2170) (by rw [phi2170]; decide)
theorem c2172 : Covered 2172 2173 := one (i := 2172) (by rw [phi2172]; decide)
theorem c2175 : Covered 2175 2176 := one (i := 2175) (by rw [phi2175]; decide)
theorem phi272 : Nat.totient 272 = 128 := step (p := 2) (m := 136) (by decide +kernel) (by decide) phi136 (by decide +kernel)
theorem phi2178 : Nat.totient 2178 = 660 := step (p := 2) (m := 1089) (by decide +kernel) (by decide) phi1089 (by decide +kernel)
theorem c2180 : Covered 2180 2181 := one (i := 2180) (by rw [phi2180]; decide)
theorem phi1092 : Nat.totient 1092 = 288 := step (p := 2) (m := 546) (by decide +kernel) (by decide) phi546 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy