import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_10
import LowerRatio_L2_11
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem c2182 : Covered 2182 2183 := one (i := 2182) (by rw [phi2182]; decide)
theorem c2183 : Covered 2183 2184 := one (i := 2183) (by rw [phi2183]; decide)
theorem phi273 : Nat.totient 273 = 144 := step (p := 3) (m := 91) (by decide +kernel) (by decide) phi91 (by decide +kernel)
theorem phi2185 : Nat.totient 2185 = 1584 := step (p := 5) (m := 437) (by decide +kernel) (by decide) phi437 (by decide +kernel)
theorem c2186 : Covered 2186 2187 := one (i := 2186) (by rw [phi2186]; decide)
theorem phi27 : Nat.totient 27 = 18 := step (p := 3) (m := 9) (by decide +kernel) (by decide) phi9 (by decide +kernel)
theorem phi2188 : Nat.totient 2188 = 1092 := step (p := 2) (m := 1094) (by decide +kernel) (by decide) phi1094 (by decide +kernel)
theorem c2189 : Covered 2189 2190 := one (i := 2189) (by rw [phi2189]; decide)
end LowerDenominators

end GoldbachEnergy