import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L1_10
import LowerRatio_L1_2
import LowerRatio_L1_3
import LowerRatio_L1_5
import LowerRatio_L1_8
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi551 : Nat.totient 551 = 504 := step (p := 19) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi49 : Nat.totient 49 = 42 := step (p := 7) (m := 7) (by decide +kernel) (by decide) phi7 (by decide +kernel)
theorem phi2206 : Nat.totient 2206 = 1102 := step (p := 2) (m := 1103) (by decide +kernel) (by decide) phi1103 (by decide +kernel)
theorem c2207 : Covered 2207 2208 := one (i := 2207) (by rw [phi2207]; decide)
theorem phi69 : Nat.totient 69 = 44 := step (p := 3) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi2209 : Nat.totient 2209 = 2162 := step (p := 47) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem phi221 : Nat.totient 221 = 192 := step (p := 13) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi737 : Nat.totient 737 = 660 := step (p := 11) (m := 67) (by decide +kernel) (by decide) phi67 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy