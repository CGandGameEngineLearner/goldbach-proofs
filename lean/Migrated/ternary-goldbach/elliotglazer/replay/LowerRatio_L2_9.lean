import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L1_1
import LowerRatio_L1_2
import LowerRatio_L1_3
import LowerRatio_L1_8
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi543 : Nat.totient 543 = 360 := step (p := 3) (m := 181) (by decide +kernel) (by decide) phi181 (by decide +kernel)
theorem phi2173 : Nat.totient 2173 = 2080 := step (p := 41) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem phi2174 : Nat.totient 2174 = 1086 := step (p := 2) (m := 1087) (by decide +kernel) (by decide) phi1087 (by decide +kernel)
theorem phi145 : Nat.totient 145 = 112 := step (p := 5) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi34 : Nat.totient 34 = 16 := step (p := 2) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi2177 : Nat.totient 2177 = 1860 := step (p := 7) (m := 311) (by decide +kernel) (by decide) phi311 (by decide +kernel)
theorem phi121 : Nat.totient 121 = 110 := step (p := 11) (m := 11) (by decide +kernel) (by decide) phi11 (by decide +kernel)
theorem c2179 : Covered 2179 2180 := one (i := 2179) (by rw [phi2179]; decide)
end LowerDenominators

end GoldbachEnergy