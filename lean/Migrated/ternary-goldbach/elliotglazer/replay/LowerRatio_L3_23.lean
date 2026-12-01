import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_25
import LowerRatio_L2_26
import LowerRatio_L2_7
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi385 : Nat.totient 385 = 240 := step (p := 5) (m := 77) (by decide +kernel) (by decide) phi77 (by decide +kernel)
theorem phi578 : Nat.totient 578 = 272 := step (p := 2) (m := 289) (by decide +kernel) (by decide) phi289 (by decide +kernel)
theorem phi2313 : Nat.totient 2313 = 1536 := step (p := 3) (m := 771) (by decide +kernel) (by decide) phi771 (by decide +kernel)
theorem phi2314 : Nat.totient 2314 = 1056 := step (p := 2) (m := 1157) (by decide +kernel) (by decide) phi1157 (by decide +kernel)
theorem c2315 : Covered 2315 2316 := one (i := 2315) (by rw [phi2315]; decide)
theorem phi1158 : Nat.totient 1158 = 384 := step (p := 2) (m := 579) (by decide +kernel) (by decide) phi579 (by decide +kernel)
theorem c2317 : Covered 2317 2318 := one (i := 2317) (by rw [phi2317]; decide)
theorem phi2318 : Nat.totient 2318 = 1080 := step (p := 2) (m := 1159) (by decide +kernel) (by decide) phi1159 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy