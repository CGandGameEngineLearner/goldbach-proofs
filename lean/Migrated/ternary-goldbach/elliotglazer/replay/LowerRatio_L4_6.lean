import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_8
import LowerRatio_L3_9
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi2175 : Nat.totient 2175 = 1120 := step (p := 3) (m := 725) (by decide +kernel) (by decide) phi725 (by decide +kernel)
theorem phi136 : Nat.totient 136 = 64 := step (p := 2) (m := 68) (by decide +kernel) (by decide) phi68 (by decide +kernel)
theorem phi1089 : Nat.totient 1089 = 660 := step (p := 3) (m := 363) (by decide +kernel) (by decide) phi363 (by decide +kernel)
theorem phi2180 : Nat.totient 2180 = 864 := step (p := 2) (m := 1090) (by decide +kernel) (by decide) phi1090 (by decide +kernel)
theorem j2182x2184 : Covered 2182 2184 := join c2182 c2183
theorem phi546 : Nat.totient 546 = 144 := step (p := 2) (m := 273) (by decide +kernel) (by decide) phi273 (by decide +kernel)
theorem c2185 : Covered 2185 2186 := one (i := 2185) (by rw [phi2185]; decide)
theorem phi81 : Nat.totient 81 = 54 := step (p := 3) (m := 27) (by decide +kernel) (by decide) phi27 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy