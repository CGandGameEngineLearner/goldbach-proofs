import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L1_1
import LowerRatio_L1_15
import LowerRatio_L1_16
import LowerRatio_L1_4
import LowerRatio_L1_6
import LowerRatio_L1_8
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi381 : Nat.totient 381 = 252 := step (p := 3) (m := 127) (by decide +kernel) (by decide) phi127 (by decide +kernel)
theorem c2287 : Covered 2287 2288 := one (i := 2287) (by rw [phi2287]; decide)
theorem phi763 : Nat.totient 763 = 648 := step (p := 7) (m := 109) (by decide +kernel) (by decide) phi109 (by decide +kernel)
theorem phi1145 : Nat.totient 1145 = 912 := step (p := 5) (m := 229) (by decide +kernel) (by decide) phi229 (by decide +kernel)
theorem phi2291 : Nat.totient 2291 = 2184 := step (p := 29) (m := 79) (by decide +kernel) (by decide) phi79 (by decide +kernel)
theorem phi573 : Nat.totient 573 = 380 := step (p := 3) (m := 191) (by decide +kernel) (by decide) phi191 (by decide +kernel)
theorem c2293 : Covered 2293 2294 := one (i := 2293) (by rw [phi2293]; decide)
theorem phi1147 : Nat.totient 1147 = 1080 := step (p := 31) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy