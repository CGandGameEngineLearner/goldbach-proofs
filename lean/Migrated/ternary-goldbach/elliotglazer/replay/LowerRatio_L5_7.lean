import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_14
import LowerRatio_L3_15
import LowerRatio_L4_10
import LowerRatio_L4_9
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem c2223 : Covered 2223 2224 := one (i := 2223) (by rw [phi2223]; decide)
theorem phi2224 : Nat.totient 2224 = 1104 := step (p := 2) (m := 1112) (by decide +kernel) (by decide) phi1112 (by decide +kernel)
theorem c2226 : Covered 2226 2227 := one (i := 2226) (by rw [phi2226]; decide)
theorem j2227x2229 : Covered 2227 2229 := join c2227 c2228
theorem j2230x2232 : Covered 2230 2232 := join c2230 c2231
theorem phi1116 : Nat.totient 1116 = 360 := step (p := 2) (m := 558) (by decide +kernel) (by decide) phi558 (by decide +kernel)
theorem j2234x2236 : Covered 2234 2236 := join c2234 c2235
theorem c2236 : Covered 2236 2237 := one (i := 2236) (by rw [phi2236]; decide)
end LowerDenominators

end GoldbachEnergy