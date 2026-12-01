import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_3
import LowerRatio_L2_4
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem c2126 : Covered 2126 2127 := one (i := 2126) (by rw [phi2126]; decide)
theorem c2127 : Covered 2127 2128 := one (i := 2127) (by rw [phi2127]; decide)
theorem phi266 : Nat.totient 266 = 108 := step (p := 2) (m := 133) (by decide +kernel) (by decide) phi133 (by decide +kernel)
theorem phi1065 : Nat.totient 1065 = 560 := step (p := 3) (m := 355) (by decide +kernel) (by decide) phi355 (by decide +kernel)
theorem phi1066 : Nat.totient 1066 = 480 := step (p := 2) (m := 533) (by decide +kernel) (by decide) phi533 (by decide +kernel)
theorem phi711 : Nat.totient 711 = 468 := step (p := 3) (m := 237) (by decide +kernel) (by decide) phi237 (by decide +kernel)
theorem phi2134 : Nat.totient 2134 = 960 := step (p := 2) (m := 1067) (by decide +kernel) (by decide) phi1067 (by decide +kernel)
theorem phi2135 : Nat.totient 2135 = 1440 := step (p := 5) (m := 427) (by decide +kernel) (by decide) phi427 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy