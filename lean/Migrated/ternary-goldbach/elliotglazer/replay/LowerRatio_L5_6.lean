import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L4_8
import LowerRatio_L4_9
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem c2204 : Covered 2204 2205 := one (i := 2204) (by rw [phi2204]; decide)
theorem phi2205 : Nat.totient 2205 = 1008 := step (p := 3) (m := 735) (by decide +kernel) (by decide) phi735 (by decide +kernel)
theorem phi552 : Nat.totient 552 = 176 := step (p := 2) (m := 276) (by decide +kernel) (by decide) phi276 (by decide +kernel)
theorem c2210 : Covered 2210 2211 := one (i := 2210) (by rw [phi2210]; decide)
theorem c2212 : Covered 2212 2213 := one (i := 2212) (by rw [phi2212]; decide)
theorem phi2214 : Nat.totient 2214 = 720 := step (p := 2) (m := 1107) (by decide +kernel) (by decide) phi1107 (by decide +kernel)
theorem c2216 : Covered 2216 2217 := one (i := 2216) (by rw [phi2216]; decide)
theorem phi2220 : Nat.totient 2220 = 576 := step (p := 2) (m := 1110) (by decide +kernel) (by decide) phi1110 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy