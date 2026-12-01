import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_21
import LowerRatio_L3_22
import LowerRatio_L3_23
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi1150 : Nat.totient 1150 = 440 := step (p := 2) (m := 575) (by decide +kernel) (by decide) phi575 (by decide +kernel)
theorem c2301 : Covered 2301 2302 := one (i := 2301) (by rw [phi2301]; decide)
theorem c2303 : Covered 2303 2304 := one (i := 2303) (by rw [phi2303]; decide)
theorem phi36 : Nat.totient 36 = 12 := step (p := 2) (m := 18) (by decide +kernel) (by decide) phi18 (by decide +kernel)
theorem j2305x2307 : Covered 2305 2307 := join c2305 c2306
theorem c2308 : Covered 2308 2309 := one (i := 2308) (by rw [phi2308]; decide)
theorem phi1155 : Nat.totient 1155 = 480 := step (p := 3) (m := 385) (by decide +kernel) (by decide) phi385 (by decide +kernel)
theorem phi1156 : Nat.totient 1156 = 544 := step (p := 2) (m := 578) (by decide +kernel) (by decide) phi578 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy