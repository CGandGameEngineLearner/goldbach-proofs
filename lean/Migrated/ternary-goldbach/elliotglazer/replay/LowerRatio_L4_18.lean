import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_25
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi1164 : Nat.totient 1164 = 384 := step (p := 2) (m := 582) (by decide +kernel) (by decide) phi582 (by decide +kernel)
theorem c2330 : Covered 2330 2331 := one (i := 2330) (by rw [phi2330]; decide)
end LowerDenominators

end GoldbachEnergy