import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_23
import LowerRatio_L3_24
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem c2313 : Covered 2313 2314 := one (i := 2313) (by rw [phi2313]; decide)
theorem c2314 : Covered 2314 2315 := one (i := 2314) (by rw [phi2314]; decide)
theorem phi2316 : Nat.totient 2316 = 768 := step (p := 2) (m := 1158) (by decide +kernel) (by decide) phi1158 (by decide +kernel)
theorem c2318 : Covered 2318 2319 := one (i := 2318) (by rw [phi2318]; decide)
theorem phi580 : Nat.totient 580 = 224 := step (p := 2) (m := 290) (by decide +kernel) (by decide) phi290 (by decide +kernel)
theorem phi1161 : Nat.totient 1161 = 756 := step (p := 3) (m := 387) (by decide +kernel) (by decide) phi387 (by decide +kernel)
theorem phi2324 : Nat.totient 2324 = 984 := step (p := 2) (m := 1162) (by decide +kernel) (by decide) phi1162 (by decide +kernel)
theorem phi2325 : Nat.totient 2325 = 1200 := step (p := 3) (m := 775) (by decide +kernel) (by decide) phi775 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy