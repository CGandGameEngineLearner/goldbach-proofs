import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_2
import LowerRatio_L3_3
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi1062 : Nat.totient 1062 = 348 := step (p := 2) (m := 531) (by decide +kernel) (by decide) phi531 (by decide +kernel)
theorem phi2125 : Nat.totient 2125 = 1600 := step (p := 5) (m := 425) (by decide +kernel) (by decide) phi425 (by decide +kernel)
theorem j2126x2128 : Covered 2126 2128 := join c2126 c2127
theorem phi532 : Nat.totient 532 = 216 := step (p := 2) (m := 266) (by decide +kernel) (by decide) phi266 (by decide +kernel)
theorem phi2130 : Nat.totient 2130 = 560 := step (p := 2) (m := 1065) (by decide +kernel) (by decide) phi1065 (by decide +kernel)
theorem phi2132 : Nat.totient 2132 = 960 := step (p := 2) (m := 1066) (by decide +kernel) (by decide) phi1066 (by decide +kernel)
theorem phi2133 : Nat.totient 2133 = 1404 := step (p := 3) (m := 711) (by decide +kernel) (by decide) phi711 (by decide +kernel)
theorem c2134 : Covered 2134 2135 := one (i := 2134) (by rw [phi2134]; decide)
end LowerDenominators

end GoldbachEnergy