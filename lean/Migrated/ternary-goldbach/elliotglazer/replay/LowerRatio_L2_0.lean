import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L1_1
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi35 : Nat.totient 35 = 24 := step (p := 5) (m := 7) (by decide +kernel) (by decide) phi7 (by decide +kernel)
theorem phi2101 : Nat.totient 2101 = 1900 := step (p := 11) (m := 191) (by decide +kernel) (by decide) phi191 (by decide +kernel)
theorem phi2102 : Nat.totient 2102 = 1050 := step (p := 2) (m := 1051) (by decide +kernel) (by decide) phi1051 (by decide +kernel)
theorem phi2103 : Nat.totient 2103 = 1400 := step (p := 3) (m := 701) (by decide +kernel) (by decide) phi701 (by decide +kernel)
theorem phi526 : Nat.totient 526 = 262 := step (p := 2) (m := 263) (by decide +kernel) (by decide) phi263 (by decide +kernel)
theorem phi2105 : Nat.totient 2105 = 1680 := step (p := 5) (m := 421) (by decide +kernel) (by decide) phi421 (by decide +kernel)
theorem phi39 : Nat.totient 39 = 24 := step (p := 3) (m := 13) (by decide +kernel) (by decide) phi13 (by decide +kernel)
theorem phi301 : Nat.totient 301 = 252 := step (p := 7) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy