import Budget
import LowerRatio_L0_0
import LowerRatio_L1_2
import LowerRatio_L1_3
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi529 : Nat.totient 529 = 506 := step (p := 23) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi2117 : Nat.totient 2117 = 2016 := step (p := 29) (m := 73) (by decide +kernel) (by decide) phi73 (by decide +kernel)
theorem phi1059 : Nat.totient 1059 = 704 := step (p := 3) (m := 353) (by decide +kernel) (by decide) phi353 (by decide +kernel)
theorem phi2119 : Nat.totient 2119 = 1944 := step (p := 13) (m := 163) (by decide +kernel) (by decide) phi163 (by decide +kernel)
theorem phi265 : Nat.totient 265 = 208 := step (p := 5) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem phi707 : Nat.totient 707 = 600 := step (p := 7) (m := 101) (by decide +kernel) (by decide) phi101 (by decide +kernel)
theorem phi2122 : Nat.totient 2122 = 1060 := step (p := 2) (m := 1061) (by decide +kernel) (by decide) phi1061 (by decide +kernel)
theorem phi2123 : Nat.totient 2123 = 1920 := step (p := 11) (m := 193) (by decide +kernel) (by decide) phi193 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy