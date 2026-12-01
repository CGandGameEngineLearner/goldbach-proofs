import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L3_11
import LowerRatio_L4_6
import LowerRatio_L4_7
import LowerRatio_L4_8
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi243 : Nat.totient 243 = 162 := step (p := 3) (m := 81) (by decide +kernel) (by decide) phi81 (by decide +kernel)
theorem c2190 : Covered 2190 2191 := one (i := 2190) (by rw [phi2190]; decide)
theorem phi2192 : Nat.totient 2192 = 1088 := step (p := 2) (m := 1096) (by decide +kernel) (by decide) phi1096 (by decide +kernel)
theorem j2193x2196 : Covered 2193 2196 := join c2193 j2194x2196
theorem phi2196 : Nat.totient 2196 = 720 := step (p := 2) (m := 1098) (by decide +kernel) (by decide) phi1098 (by decide +kernel)
theorem j2198x2200 : Covered 2198 2200 := join c2198 c2199
theorem phi1100 : Nat.totient 1100 = 400 := step (p := 2) (m := 550) (by decide +kernel) (by decide) phi550 (by decide +kernel)
theorem j2201x2203 : Covered 2201 2203 := join c2201 c2202
end LowerDenominators

end GoldbachEnergy