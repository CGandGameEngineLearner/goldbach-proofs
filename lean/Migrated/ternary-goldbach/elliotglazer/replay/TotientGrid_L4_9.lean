import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_10
import TotientGrid_L3_3
import TotientGrid_L3_5
import TotientGrid_L3_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi248 : Nat.totient 248 = 120 := step (p := 2) (m := 124) (by decide +kernel) (by decide) phi124 (by decide +kernel)
theorem phi250 : Nat.totient 250 = 100 := step (p := 2) (m := 125) (by decide +kernel) (by decide) phi125 (by decide +kernel)
theorem cell129 : Covered 129 130 := singleton (i := 129) (by rw [show 2*129 = 258 by decide, phi258]; decide +kernel)
theorem phi260 : Nat.totient 260 = 96 := step (p := 2) (m := 130) (by decide +kernel) (by decide) phi130 (by decide +kernel)
theorem cell133 : Covered 133 134 := singleton (i := 133) (by rw [show 2*133 = 266 by decide, phi266]; decide +kernel)
theorem cell134 : Covered 134 135 := singleton (i := 134) (by rw [show 2*134 = 268 by decide, phi268]; decide +kernel)
theorem phi135 : Nat.totient 135 = 72 := step (p := 3) (m := 45) (by decide +kernel) (by decide) phi45 (by decide +kernel)
theorem phi276 : Nat.totient 276 = 88 := step (p := 2) (m := 138) (by decide +kernel) (by decide) phi138 (by decide +kernel)
end GoldbachEnergy
