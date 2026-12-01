import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_5
import LowerRatio_L3_6
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi2148 : Nat.totient 2148 = 712 := step (p := 2) (m := 1074) (by decide +kernel) (by decide) phi1074 (by decide +kernel)
theorem phi2150 : Nat.totient 2150 = 840 := step (p := 2) (m := 1075) (by decide +kernel) (by decide) phi1075 (by decide +kernel)
theorem c2151 : Covered 2151 2152 := one (i := 2151) (by rw [phi2151]; decide)
theorem phi2152 : Nat.totient 2152 = 1072 := step (p := 2) (m := 1076) (by decide +kernel) (by decide) phi1076 (by decide +kernel)
theorem c2154 : Covered 2154 2155 := one (i := 2154) (by rw [phi2154]; decide)
theorem phi1078 : Nat.totient 1078 = 420 := step (p := 2) (m := 539) (by decide +kernel) (by decide) phi539 (by decide +kernel)
theorem c2158 : Covered 2158 2159 := one (i := 2158) (by rw [phi2158]; decide)
theorem phi135 : Nat.totient 135 = 72 := step (p := 3) (m := 45) (by decide +kernel) (by decide) phi45 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy