import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L1_15
import LowerRatio_L1_2
import LowerRatio_L1_3
import LowerRatio_L1_5
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi1139 : Nat.totient 1139 = 1056 := step (p := 17) (m := 67) (by decide +kernel) (by decide) phi67 (by decide +kernel)
theorem phi2279 : Nat.totient 2279 = 2184 := step (p := 43) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem phi95 : Nat.totient 95 = 72 := step (p := 5) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem c2281 : Covered 2281 2282 := one (i := 2281) (by rw [phi2281]; decide)
theorem phi1141 : Nat.totient 1141 = 972 := step (p := 7) (m := 163) (by decide +kernel) (by decide) phi163 (by decide +kernel)
theorem phi2283 : Nat.totient 2283 = 1520 := step (p := 3) (m := 761) (by decide +kernel) (by decide) phi761 (by decide +kernel)
theorem phi1142 : Nat.totient 1142 = 570 := step (p := 2) (m := 571) (by decide +kernel) (by decide) phi571 (by decide +kernel)
theorem phi2285 : Nat.totient 2285 = 1824 := step (p := 5) (m := 457) (by decide +kernel) (by decide) phi457 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy