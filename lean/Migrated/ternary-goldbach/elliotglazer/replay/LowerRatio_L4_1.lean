import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_1
import LowerRatio_L3_2
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi132 : Nat.totient 132 = 40 := step (p := 2) (m := 66) (by decide +kernel) (by decide) phi66 (by decide +kernel)
theorem c2114 : Covered 2114 2115 := one (i := 2114) (by rw [phi2114]; decide)
theorem phi2115 : Nat.totient 2115 = 1104 := step (p := 3) (m := 705) (by decide +kernel) (by decide) phi705 (by decide +kernel)
theorem phi2116 : Nat.totient 2116 = 1012 := step (p := 2) (m := 1058) (by decide +kernel) (by decide) phi1058 (by decide +kernel)
theorem c2118 : Covered 2118 2119 := one (i := 2118) (by rw [phi2118]; decide)
theorem phi1060 : Nat.totient 1060 = 416 := step (p := 2) (m := 530) (by decide +kernel) (by decide) phi530 (by decide +kernel)
theorem c2121 : Covered 2121 2122 := one (i := 2121) (by rw [phi2121]; decide)
theorem j2122x2124 : Covered 2122 2124 := join c2122 c2123
end LowerDenominators

end GoldbachEnergy