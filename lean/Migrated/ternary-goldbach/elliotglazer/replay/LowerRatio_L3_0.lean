import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_0
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi175 : Nat.totient 175 = 120 := step (p := 5) (m := 35) (by decide +kernel) (by decide) phi35 (by decide +kernel)
theorem c2101 : Covered 2101 2102 := one (i := 2101) (by rw [phi2101]; decide)
theorem c2102 : Covered 2102 2103 := one (i := 2102) (by rw [phi2102]; decide)
theorem c2103 : Covered 2103 2104 := one (i := 2103) (by rw [phi2103]; decide)
theorem phi1052 : Nat.totient 1052 = 524 := step (p := 2) (m := 526) (by decide +kernel) (by decide) phi526 (by decide +kernel)
theorem c2105 : Covered 2105 2106 := one (i := 2105) (by rw [phi2105]; decide)
theorem phi117 : Nat.totient 117 = 72 := step (p := 3) (m := 39) (by decide +kernel) (by decide) phi39 (by decide +kernel)
theorem phi2107 : Nat.totient 2107 = 1764 := step (p := 7) (m := 301) (by decide +kernel) (by decide) phi301 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy