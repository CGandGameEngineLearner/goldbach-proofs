import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_22
import LowerRatio_L2_23
import LowerRatio_L2_5
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi2282 : Nat.totient 2282 = 972 := step (p := 2) (m := 1141) (by decide +kernel) (by decide) phi1141 (by decide +kernel)
theorem c2283 : Covered 2283 2284 := one (i := 2283) (by rw [phi2283]; decide)
theorem phi2284 : Nat.totient 2284 = 1140 := step (p := 2) (m := 1142) (by decide +kernel) (by decide) phi1142 (by decide +kernel)
theorem c2285 : Covered 2285 2286 := one (i := 2285) (by rw [phi2285]; decide)
theorem phi1143 : Nat.totient 1143 = 756 := step (p := 3) (m := 381) (by decide +kernel) (by decide) phi381 (by decide +kernel)
theorem phi286 : Nat.totient 286 = 120 := step (p := 2) (m := 143) (by decide +kernel) (by decide) phi143 (by decide +kernel)
theorem phi2289 : Nat.totient 2289 = 1296 := step (p := 3) (m := 763) (by decide +kernel) (by decide) phi763 (by decide +kernel)
theorem phi2290 : Nat.totient 2290 = 912 := step (p := 2) (m := 1145) (by decide +kernel) (by decide) phi1145 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy