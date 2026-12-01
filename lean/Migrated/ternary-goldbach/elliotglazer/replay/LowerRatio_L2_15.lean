import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L1_1
import LowerRatio_L1_11
import LowerRatio_L1_2
import LowerRatio_L1_3
import LowerRatio_L1_4
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi185 : Nat.totient 185 = 144 := step (p := 5) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem c2221 : Covered 2221 2222 := one (i := 2221) (by rw [phi2221]; decide)
theorem phi1111 : Nat.totient 1111 = 1000 := step (p := 11) (m := 101) (by decide +kernel) (by decide) phi101 (by decide +kernel)
theorem phi247 : Nat.totient 247 = 216 := step (p := 13) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi278 : Nat.totient 278 = 138 := step (p := 2) (m := 139) (by decide +kernel) (by decide) phi139 (by decide +kernel)
theorem phi445 : Nat.totient 445 = 352 := step (p := 5) (m := 89) (by decide +kernel) (by decide) phi89 (by decide +kernel)
theorem phi371 : Nat.totient 371 = 312 := step (p := 7) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem phi2227 : Nat.totient 2227 = 2080 := step (p := 17) (m := 131) (by decide +kernel) (by decide) phi131 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy