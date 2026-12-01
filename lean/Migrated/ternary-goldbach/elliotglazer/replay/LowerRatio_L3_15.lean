import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_0
import LowerRatio_L2_16
import LowerRatio_L2_17
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem c2234 : Covered 2234 2235 := one (i := 2234) (by rw [phi2234]; decide)
theorem phi2235 : Nat.totient 2235 = 1184 := step (p := 3) (m := 745) (by decide +kernel) (by decide) phi745 (by decide +kernel)
theorem phi1118 : Nat.totient 1118 = 504 := step (p := 2) (m := 559) (by decide +kernel) (by decide) phi559 (by decide +kernel)
theorem phi2238 : Nat.totient 2238 = 744 := step (p := 2) (m := 1119) (by decide +kernel) (by decide) phi1119 (by decide +kernel)
theorem phi70 : Nat.totient 70 = 24 := step (p := 2) (m := 35) (by decide +kernel) (by decide) phi35 (by decide +kernel)
theorem phi747 : Nat.totient 747 = 492 := step (p := 3) (m := 249) (by decide +kernel) (by decide) phi249 (by decide +kernel)
theorem phi2242 : Nat.totient 2242 = 1044 := step (p := 2) (m := 1121) (by decide +kernel) (by decide) phi1121 (by decide +kernel)
theorem phi561 : Nat.totient 561 = 320 := step (p := 3) (m := 187) (by decide +kernel) (by decide) phi187 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy