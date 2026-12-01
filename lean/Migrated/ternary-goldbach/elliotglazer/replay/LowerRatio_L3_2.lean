import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_2
import LowerRatio_L2_3
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi2118 : Nat.totient 2118 = 704 := step (p := 2) (m := 1059) (by decide +kernel) (by decide) phi1059 (by decide +kernel)
theorem c2119 : Covered 2119 2120 := one (i := 2119) (by rw [phi2119]; decide)
theorem phi530 : Nat.totient 530 = 208 := step (p := 2) (m := 265) (by decide +kernel) (by decide) phi265 (by decide +kernel)
theorem phi2121 : Nat.totient 2121 = 1200 := step (p := 3) (m := 707) (by decide +kernel) (by decide) phi707 (by decide +kernel)
theorem c2122 : Covered 2122 2123 := one (i := 2122) (by rw [phi2122]; decide)
theorem c2123 : Covered 2123 2124 := one (i := 2123) (by rw [phi2123]; decide)
theorem phi531 : Nat.totient 531 = 348 := step (p := 3) (m := 177) (by decide +kernel) (by decide) phi177 (by decide +kernel)
theorem phi425 : Nat.totient 425 = 320 := step (p := 5) (m := 85) (by decide +kernel) (by decide) phi85 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy