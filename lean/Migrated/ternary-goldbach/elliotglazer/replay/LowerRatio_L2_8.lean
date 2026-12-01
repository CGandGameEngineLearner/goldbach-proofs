import Budget
import LowerRatio_L0_0
import LowerRatio_L1_1
import LowerRatio_L1_3
import LowerRatio_L1_7
import LowerRatio_L1_8
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi1082 : Nat.totient 1082 = 540 := step (p := 2) (m := 541) (by decide +kernel) (by decide) phi541 (by decide +kernel)
theorem phi2165 : Nat.totient 2165 = 1728 := step (p := 5) (m := 433) (by decide +kernel) (by decide) phi433 (by decide +kernel)
theorem phi361 : Nat.totient 361 = 342 := step (p := 19) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi2167 : Nat.totient 2167 = 1960 := step (p := 11) (m := 197) (by decide +kernel) (by decide) phi197 (by decide +kernel)
theorem phi542 : Nat.totient 542 = 270 := step (p := 2) (m := 271) (by decide +kernel) (by decide) phi271 (by decide +kernel)
theorem phi723 : Nat.totient 723 = 480 := step (p := 3) (m := 241) (by decide +kernel) (by decide) phi241 (by decide +kernel)
theorem phi217 : Nat.totient 217 = 180 := step (p := 7) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi2171 : Nat.totient 2171 = 1992 := step (p := 13) (m := 167) (by decide +kernel) (by decide) phi167 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy