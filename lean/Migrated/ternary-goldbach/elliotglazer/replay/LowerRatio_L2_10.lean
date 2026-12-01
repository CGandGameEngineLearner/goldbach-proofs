import Budget
import LowerRatio_L0_0
import LowerRatio_L1_1
import LowerRatio_L1_2
import LowerRatio_L1_3
import LowerRatio_L1_8
import LowerRatio_L1_9
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi545 : Nat.totient 545 = 432 := step (p := 5) (m := 109) (by decide +kernel) (by decide) phi109 (by decide +kernel)
theorem phi2181 : Nat.totient 2181 = 1452 := step (p := 3) (m := 727) (by decide +kernel) (by decide) phi727 (by decide +kernel)
theorem phi2182 : Nat.totient 2182 = 1090 := step (p := 2) (m := 1091) (by decide +kernel) (by decide) phi1091 (by decide +kernel)
theorem phi2183 : Nat.totient 2183 = 2088 := step (p := 37) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem phi91 : Nat.totient 91 = 72 := step (p := 7) (m := 13) (by decide +kernel) (by decide) phi13 (by decide +kernel)
theorem phi437 : Nat.totient 437 = 396 := step (p := 19) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi2186 : Nat.totient 2186 = 1092 := step (p := 2) (m := 1093) (by decide +kernel) (by decide) phi1093 (by decide +kernel)
theorem phi9 : Nat.totient 9 = 6 := step (p := 3) (m := 3) (by decide +kernel) (by decide) phi3 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy