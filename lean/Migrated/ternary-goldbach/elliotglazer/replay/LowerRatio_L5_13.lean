import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_25
import LowerRatio_L4_17
import LowerRatio_L4_18
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem c2324 : Covered 2324 2325 := one (i := 2324) (by rw [phi2324]; decide)
theorem c2325 : Covered 2325 2326 := one (i := 2325) (by rw [phi2325]; decide)
theorem phi2328 : Nat.totient 2328 = 768 := step (p := 2) (m := 1164) (by decide +kernel) (by decide) phi1164 (by decide +kernel)
theorem j2329x2331 : Covered 2329 2331 := join c2329 c2330
end LowerDenominators

end GoldbachEnergy