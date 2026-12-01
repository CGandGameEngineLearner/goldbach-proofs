import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_11
import LowerRatio_L2_12
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi1095 : Nat.totient 1095 = 576 := step (p := 3) (m := 365) (by decide +kernel) (by decide) phi365 (by decide +kernel)
theorem c2191 : Covered 2191 2192 := one (i := 2191) (by rw [phi2191]; decide)
theorem phi548 : Nat.totient 548 = 272 := step (p := 2) (m := 274) (by decide +kernel) (by decide) phi274 (by decide +kernel)
theorem phi2193 : Nat.totient 2193 = 1344 := step (p := 3) (m := 731) (by decide +kernel) (by decide) phi731 (by decide +kernel)
theorem c2194 : Covered 2194 2195 := one (i := 2194) (by rw [phi2194]; decide)
theorem c2195 : Covered 2195 2196 := one (i := 2195) (by rw [phi2195]; decide)
theorem phi549 : Nat.totient 549 = 360 := step (p := 3) (m := 183) (by decide +kernel) (by decide) phi183 (by decide +kernel)
theorem phi2197 : Nat.totient 2197 = 2028 := step (p := 13) (m := 169) (by decide +kernel) (by decide) phi169 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy