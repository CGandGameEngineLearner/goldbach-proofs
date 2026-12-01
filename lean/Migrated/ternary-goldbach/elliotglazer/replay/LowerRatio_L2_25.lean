import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L1_16
import LowerRatio_L1_17
import LowerRatio_L1_3
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi2305 : Nat.totient 2305 = 1840 := step (p := 5) (m := 461) (by decide +kernel) (by decide) phi461 (by decide +kernel)
theorem phi2306 : Nat.totient 2306 = 1152 := step (p := 2) (m := 1153) (by decide +kernel) (by decide) phi1153 (by decide +kernel)
theorem phi2307 : Nat.totient 2307 = 1536 := step (p := 3) (m := 769) (by decide +kernel) (by decide) phi769 (by decide +kernel)
theorem phi1154 : Nat.totient 1154 = 576 := step (p := 2) (m := 577) (by decide +kernel) (by decide) phi577 (by decide +kernel)
theorem c2309 : Covered 2309 2310 := one (i := 2309) (by rw [phi2309]; decide)
theorem c2311 : Covered 2311 2312 := one (i := 2311) (by rw [phi2311]; decide)
theorem phi289 : Nat.totient 289 = 272 := step (p := 17) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi771 : Nat.totient 771 = 512 := step (p := 3) (m := 257) (by decide +kernel) (by decide) phi257 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy