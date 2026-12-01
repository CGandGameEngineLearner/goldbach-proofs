import Budget
import LowerRatio_L0_0
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi13 : Nat.totient 13 = 12 := step (p := 13) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi43 : Nat.totient 43 = 42 := step (p := 43) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi31 : Nat.totient 31 = 30 := step (p := 31) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi37 : Nat.totient 37 = 36 := step (p := 37) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi211 : Nat.totient 211 = 210 := step (p := 211) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2111 : Nat.totient 2111 = 2110 := step (p := 2111) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi11 : Nat.totient 11 = 10 := step (p := 11) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2113 : Nat.totient 2113 = 2112 := step (p := 2113) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy