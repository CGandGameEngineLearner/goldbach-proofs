import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_0
import LowerRatio_L3_1
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi525 : Nat.totient 525 = 240 := step (p := 3) (m := 175) (by decide +kernel) (by decide) phi175 (by decide +kernel)
theorem j2101x2103 : Covered 2101 2103 := join c2101 c2102
theorem phi2104 : Nat.totient 2104 = 1048 := step (p := 2) (m := 1052) (by decide +kernel) (by decide) phi1052 (by decide +kernel)
theorem phi351 : Nat.totient 351 = 216 := step (p := 3) (m := 117) (by decide +kernel) (by decide) phi117 (by decide +kernel)
theorem c2107 : Covered 2107 2108 := one (i := 2107) (by rw [phi2107]; decide)
theorem phi2108 : Nat.totient 2108 = 960 := step (p := 2) (m := 1054) (by decide +kernel) (by decide) phi1054 (by decide +kernel)
theorem c2109 : Covered 2109 2110 := one (i := 2109) (by rw [phi2109]; decide)
theorem c2110 : Covered 2110 2111 := one (i := 2110) (by rw [phi2110]; decide)
end LowerDenominators

end GoldbachEnergy