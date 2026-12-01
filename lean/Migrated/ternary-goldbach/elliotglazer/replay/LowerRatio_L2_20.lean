import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L1_14
import LowerRatio_L1_2
import LowerRatio_L1_3
import LowerRatio_L1_7
import LowerRatio_L1_8
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi323 : Nat.totient 323 = 288 := step (p := 17) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi377 : Nat.totient 377 = 336 := step (p := 13) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi2263 : Nat.totient 2263 = 2160 := step (p := 31) (m := 73) (by decide +kernel) (by decide) phi73 (by decide +kernel)
theorem phi566 : Nat.totient 566 = 282 := step (p := 2) (m := 283) (by decide +kernel) (by decide) phi283 (by decide +kernel)
theorem phi755 : Nat.totient 755 = 600 := step (p := 5) (m := 151) (by decide +kernel) (by decide) phi151 (by decide +kernel)
theorem phi1133 : Nat.totient 1133 = 1020 := step (p := 11) (m := 103) (by decide +kernel) (by decide) phi103 (by decide +kernel)
theorem c2267 : Covered 2267 2268 := one (i := 2267) (by rw [phi2267]; decide)
theorem phi21 : Nat.totient 21 = 12 := step (p := 3) (m := 7) (by decide +kernel) (by decide) phi7 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy