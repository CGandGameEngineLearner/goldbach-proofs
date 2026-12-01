import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_12
import LowerRatio_L2_13
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi2198 : Nat.totient 2198 = 936 := step (p := 2) (m := 1099) (by decide +kernel) (by decide) phi1099 (by decide +kernel)
theorem c2199 : Covered 2199 2200 := one (i := 2199) (by rw [phi2199]; decide)
theorem phi275 : Nat.totient 275 = 200 := step (p := 5) (m := 55) (by decide +kernel) (by decide) phi55 (by decide +kernel)
theorem c2201 : Covered 2201 2202 := one (i := 2201) (by rw [phi2201]; decide)
theorem phi2202 : Nat.totient 2202 = 732 := step (p := 2) (m := 1101) (by decide +kernel) (by decide) phi1101 (by decide +kernel)
theorem phi1102 : Nat.totient 1102 = 504 := step (p := 2) (m := 551) (by decide +kernel) (by decide) phi551 (by decide +kernel)
theorem phi245 : Nat.totient 245 = 168 := step (p := 5) (m := 49) (by decide +kernel) (by decide) phi49 (by decide +kernel)
theorem c2206 : Covered 2206 2207 := one (i := 2206) (by rw [phi2206]; decide)
end LowerDenominators

end GoldbachEnergy