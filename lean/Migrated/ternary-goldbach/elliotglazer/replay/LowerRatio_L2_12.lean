import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L1_1
import LowerRatio_L1_10
import LowerRatio_L1_4
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi183 : Nat.totient 183 = 120 := step (p := 3) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
theorem phi169 : Nat.totient 169 = 156 := step (p := 13) (m := 13) (by decide +kernel) (by decide) phi13 (by decide +kernel)
theorem phi1099 : Nat.totient 1099 = 936 := step (p := 7) (m := 157) (by decide +kernel) (by decide) phi157 (by decide +kernel)
theorem phi2199 : Nat.totient 2199 = 1464 := step (p := 3) (m := 733) (by decide +kernel) (by decide) phi733 (by decide +kernel)
theorem phi55 : Nat.totient 55 = 40 := step (p := 5) (m := 11) (by decide +kernel) (by decide) phi11 (by decide +kernel)
theorem phi2201 : Nat.totient 2201 = 2100 := step (p := 31) (m := 71) (by decide +kernel) (by decide) phi71 (by decide +kernel)
theorem phi1101 : Nat.totient 1101 = 732 := step (p := 3) (m := 367) (by decide +kernel) (by decide) phi367 (by decide +kernel)
theorem c2203 : Covered 2203 2204 := one (i := 2203) (by rw [phi2203]; decide)
end LowerDenominators

end GoldbachEnergy