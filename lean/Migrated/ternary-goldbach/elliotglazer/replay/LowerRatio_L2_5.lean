import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L1_1
import LowerRatio_L1_3
import LowerRatio_L1_5
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi535 : Nat.totient 535 = 424 := step (p := 5) (m := 107) (by decide +kernel) (by decide) phi107 (by decide +kernel)
theorem c2141 : Covered 2141 2142 := one (i := 2141) (by rw [phi2141]; decide)
theorem phi119 : Nat.totient 119 = 96 := step (p := 7) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem c2143 : Covered 2143 2144 := one (i := 2143) (by rw [phi2143]; decide)
theorem phi134 : Nat.totient 134 = 66 := step (p := 2) (m := 67) (by decide +kernel) (by decide) phi67 (by decide +kernel)
theorem phi143 : Nat.totient 143 = 120 := step (p := 11) (m := 13) (by decide +kernel) (by decide) phi13 (by decide +kernel)
theorem phi1073 : Nat.totient 1073 = 1008 := step (p := 29) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi2147 : Nat.totient 2147 = 2016 := step (p := 19) (m := 113) (by decide +kernel) (by decide) phi113 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy