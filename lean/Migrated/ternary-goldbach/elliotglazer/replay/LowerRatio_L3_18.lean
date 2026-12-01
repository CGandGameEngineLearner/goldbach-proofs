import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_20
import LowerRatio_L2_21
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi1131 : Nat.totient 1131 = 672 := step (p := 3) (m := 377) (by decide +kernel) (by decide) phi377 (by decide +kernel)
theorem c2263 : Covered 2263 2264 := one (i := 2263) (by rw [phi2263]; decide)
theorem phi1132 : Nat.totient 1132 = 564 := step (p := 2) (m := 566) (by decide +kernel) (by decide) phi566 (by decide +kernel)
theorem phi2265 : Nat.totient 2265 = 1200 := step (p := 3) (m := 755) (by decide +kernel) (by decide) phi755 (by decide +kernel)
theorem phi2266 : Nat.totient 2266 = 1020 := step (p := 2) (m := 1133) (by decide +kernel) (by decide) phi1133 (by decide +kernel)
theorem phi63 : Nat.totient 63 = 36 := step (p := 3) (m := 21) (by decide +kernel) (by decide) phi21 (by decide +kernel)
theorem phi2270 : Nat.totient 2270 = 904 := step (p := 2) (m := 1135) (by decide +kernel) (by decide) phi1135 (by decide +kernel)
theorem c2271 : Covered 2271 2272 := one (i := 2271) (by rw [phi2271]; decide)
end LowerDenominators

end GoldbachEnergy