import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_1
import LowerRatio_L4_0
import LowerRatio_L4_1
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi1050 : Nat.totient 1050 = 240 := step (p := 2) (m := 525) (by decide +kernel) (by decide) phi525 (by decide +kernel)
theorem c2104 : Covered 2104 2105 := one (i := 2104) (by rw [phi2104]; decide)
theorem phi1053 : Nat.totient 1053 = 648 := step (p := 3) (m := 351) (by decide +kernel) (by decide) phi351 (by decide +kernel)
theorem c2108 : Covered 2108 2109 := one (i := 2108) (by rw [phi2108]; decide)
theorem j2110x2112 : Covered 2110 2112 := join c2110 c2111
theorem phi264 : Nat.totient 264 = 80 := step (p := 2) (m := 132) (by decide +kernel) (by decide) phi132 (by decide +kernel)
theorem c2115 : Covered 2115 2116 := one (i := 2115) (by rw [phi2115]; decide)
theorem c2116 : Covered 2116 2117 := one (i := 2116) (by rw [phi2116]; decide)
end LowerDenominators

end GoldbachEnergy