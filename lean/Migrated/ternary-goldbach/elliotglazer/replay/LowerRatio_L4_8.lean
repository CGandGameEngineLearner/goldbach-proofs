import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_11
import LowerRatio_L3_12
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi550 : Nat.totient 550 = 200 := step (p := 2) (m := 275) (by decide +kernel) (by decide) phi275 (by decide +kernel)
theorem c2202 : Covered 2202 2203 := one (i := 2202) (by rw [phi2202]; decide)
theorem phi2204 : Nat.totient 2204 = 1008 := step (p := 2) (m := 1102) (by decide +kernel) (by decide) phi1102 (by decide +kernel)
theorem phi735 : Nat.totient 735 = 336 := step (p := 3) (m := 245) (by decide +kernel) (by decide) phi245 (by decide +kernel)
theorem phi276 : Nat.totient 276 = 88 := step (p := 2) (m := 138) (by decide +kernel) (by decide) phi138 (by decide +kernel)
theorem phi2210 : Nat.totient 2210 = 768 := step (p := 2) (m := 1105) (by decide +kernel) (by decide) phi1105 (by decide +kernel)
theorem c2211 : Covered 2211 2212 := one (i := 2211) (by rw [phi2211]; decide)
theorem phi2212 : Nat.totient 2212 = 936 := step (p := 2) (m := 1106) (by decide +kernel) (by decide) phi1106 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy