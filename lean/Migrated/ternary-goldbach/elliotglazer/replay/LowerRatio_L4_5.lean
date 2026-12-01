import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_6
import LowerRatio_L3_7
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem c2162 : Covered 2162 2163 := one (i := 2162) (by rw [phi2162]; decide)
theorem c2163 : Covered 2163 2164 := one (i := 2163) (by rw [phi2163]; decide)
theorem c2164 : Covered 2164 2165 := one (i := 2164) (by rw [phi2164]; decide)
theorem phi2166 : Nat.totient 2166 = 684 := step (p := 2) (m := 1083) (by decide +kernel) (by decide) phi1083 (by decide +kernel)
theorem phi2168 : Nat.totient 2168 = 1080 := step (p := 2) (m := 1084) (by decide +kernel) (by decide) phi1084 (by decide +kernel)
theorem c2169 : Covered 2169 2170 := one (i := 2169) (by rw [phi2169]; decide)
theorem phi2170 : Nat.totient 2170 = 720 := step (p := 2) (m := 1085) (by decide +kernel) (by decide) phi1085 (by decide +kernel)
theorem phi2172 : Nat.totient 2172 = 720 := step (p := 2) (m := 1086) (by decide +kernel) (by decide) phi1086 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy