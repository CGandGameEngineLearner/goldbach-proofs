import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L1_1
import LowerRatio_L1_4
import LowerRatio_L1_5
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi533 : Nat.totient 533 = 480 := step (p := 13) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem phi237 : Nat.totient 237 = 156 := step (p := 3) (m := 79) (by decide +kernel) (by decide) phi79 (by decide +kernel)
theorem phi1067 : Nat.totient 1067 = 960 := step (p := 11) (m := 97) (by decide +kernel) (by decide) phi97 (by decide +kernel)
theorem phi427 : Nat.totient 427 = 360 := step (p := 7) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
theorem phi267 : Nat.totient 267 = 176 := step (p := 3) (m := 89) (by decide +kernel) (by decide) phi89 (by decide +kernel)
theorem c2137 : Covered 2137 2138 := one (i := 2137) (by rw [phi2137]; decide)
theorem phi2138 : Nat.totient 2138 = 1068 := step (p := 2) (m := 1069) (by decide +kernel) (by decide) phi1069 (by decide +kernel)
theorem phi713 : Nat.totient 713 = 660 := step (p := 23) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy