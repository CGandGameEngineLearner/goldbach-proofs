import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_15
import LowerRatio_L2_16
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi1113 : Nat.totient 1113 = 624 := step (p := 3) (m := 371) (by decide +kernel) (by decide) phi371 (by decide +kernel)
theorem c2227 : Covered 2227 2228 := one (i := 2227) (by rw [phi2227]; decide)
theorem phi2228 : Nat.totient 2228 = 1112 := step (p := 2) (m := 1114) (by decide +kernel) (by decide) phi1114 (by decide +kernel)
theorem c2229 : Covered 2229 2230 := one (i := 2229) (by rw [phi2229]; decide)
theorem phi2230 : Nat.totient 2230 = 888 := step (p := 2) (m := 1115) (by decide +kernel) (by decide) phi1115 (by decide +kernel)
theorem c2231 : Covered 2231 2232 := one (i := 2231) (by rw [phi2231]; decide)
theorem phi279 : Nat.totient 279 = 180 := step (p := 3) (m := 93) (by decide +kernel) (by decide) phi93 (by decide +kernel)
theorem phi2233 : Nat.totient 2233 = 1680 := step (p := 7) (m := 319) (by decide +kernel) (by decide) phi319 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy