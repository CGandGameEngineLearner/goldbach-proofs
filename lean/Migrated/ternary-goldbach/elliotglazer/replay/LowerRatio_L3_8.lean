import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_10
import LowerRatio_L2_9
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem c2173 : Covered 2173 2174 := one (i := 2173) (by rw [phi2173]; decide)
theorem c2174 : Covered 2174 2175 := one (i := 2174) (by rw [phi2174]; decide)
theorem phi725 : Nat.totient 725 = 560 := step (p := 5) (m := 145) (by decide +kernel) (by decide) phi145 (by decide +kernel)
theorem phi68 : Nat.totient 68 = 32 := step (p := 2) (m := 34) (by decide +kernel) (by decide) phi34 (by decide +kernel)
theorem c2177 : Covered 2177 2178 := one (i := 2177) (by rw [phi2177]; decide)
theorem phi363 : Nat.totient 363 = 220 := step (p := 3) (m := 121) (by decide +kernel) (by decide) phi121 (by decide +kernel)
theorem phi1090 : Nat.totient 1090 = 432 := step (p := 2) (m := 545) (by decide +kernel) (by decide) phi545 (by decide +kernel)
theorem c2181 : Covered 2181 2182 := one (i := 2181) (by rw [phi2181]; decide)
end LowerDenominators

end GoldbachEnergy