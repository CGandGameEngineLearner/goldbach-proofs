import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L1_3
import LowerRatio_L1_4
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi177 : Nat.totient 177 = 116 := step (p := 3) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem phi85 : Nat.totient 85 = 64 := step (p := 5) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi2126 : Nat.totient 2126 = 1062 := step (p := 2) (m := 1063) (by decide +kernel) (by decide) phi1063 (by decide +kernel)
theorem phi2127 : Nat.totient 2127 = 1416 := step (p := 3) (m := 709) (by decide +kernel) (by decide) phi709 (by decide +kernel)
theorem phi133 : Nat.totient 133 = 108 := step (p := 7) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem c2129 : Covered 2129 2130 := one (i := 2129) (by rw [phi2129]; decide)
theorem phi355 : Nat.totient 355 = 280 := step (p := 5) (m := 71) (by decide +kernel) (by decide) phi71 (by decide +kernel)
theorem c2131 : Covered 2131 2132 := one (i := 2131) (by rw [phi2131]; decide)
end LowerDenominators

end GoldbachEnergy