import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_4
import LowerRatio_L4_2
import LowerRatio_L4_3
import LowerRatio_L4_4
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem c2133 : Covered 2133 2134 := one (i := 2133) (by rw [phi2133]; decide)
theorem phi2136 : Nat.totient 2136 = 704 := step (p := 2) (m := 1068) (by decide +kernel) (by decide) phi1068 (by decide +kernel)
theorem j2138x2140 : Covered 2138 2140 := join c2138 c2139
theorem c2140 : Covered 2140 2141 := one (i := 2140) (by rw [phi2140]; decide)
theorem phi2142 : Nat.totient 2142 = 576 := step (p := 2) (m := 1071) (by decide +kernel) (by decide) phi1071 (by decide +kernel)
theorem phi1072 : Nat.totient 1072 = 528 := step (p := 2) (m := 536) (by decide +kernel) (by decide) phi536 (by decide +kernel)
theorem c2145 : Covered 2145 2146 := one (i := 2145) (by rw [phi2145]; decide)
theorem c2148 : Covered 2148 2149 := one (i := 2148) (by rw [phi2148]; decide)
end LowerDenominators

end GoldbachEnergy