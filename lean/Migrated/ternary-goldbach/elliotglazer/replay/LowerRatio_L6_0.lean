import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_0
import LowerRatio_L4_0
import LowerRatio_L5_0
import LowerRatio_L5_1
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi2100 : Nat.totient 2100 = 480 := step (p := 2) (m := 1050) (by decide +kernel) (by decide) phi1050 (by decide +kernel)
theorem j2103x2105 : Covered 2103 2105 := join c2103 c2104
theorem phi2106 : Nat.totient 2106 = 648 := step (p := 2) (m := 1053) (by decide +kernel) (by decide) phi1053 (by decide +kernel)
theorem j2108x2110 : Covered 2108 2110 := join c2108 c2109
theorem phi528 : Nat.totient 528 = 160 := step (p := 2) (m := 264) (by decide +kernel) (by decide) phi264 (by decide +kernel)
theorem j2115x2117 : Covered 2115 2117 := join c2115 c2116
theorem c2120 : Covered 2120 2121 := one (i := 2120) (by rw [phi2120]; decide)
theorem c2124 : Covered 2124 2125 := one (i := 2124) (by rw [phi2124]; decide)
end LowerDenominators

end GoldbachEnergy