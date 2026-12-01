import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_4
import TotientGrid_L4_5
import TotientGrid_L4_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell125 : Covered 125 126 := singleton (i := 125) (by rw [show 2*125 = 250 by decide, phi250]; decide +kernel)
theorem phi252 : Nat.totient 252 = 72 := step (p := 2) (m := 126) (by decide +kernel) (by decide) phi126 (by decide +kernel)
theorem cell130 : Covered 130 131 := singleton (i := 130) (by rw [show 2*130 = 260 by decide, phi260]; decide +kernel)
theorem phi264 : Nat.totient 264 = 80 := step (p := 2) (m := 132) (by decide +kernel) (by decide) phi132 (by decide +kernel)
theorem phi270 : Nat.totient 270 = 72 := step (p := 2) (m := 135) (by decide +kernel) (by decide) phi135 (by decide +kernel)
theorem phi272 : Nat.totient 272 = 128 := step (p := 2) (m := 136) (by decide +kernel) (by decide) phi136 (by decide +kernel)
theorem cell138 : Covered 138 139 := singleton (i := 138) (by rw [show 2*138 = 276 by decide, phi276]; decide +kernel)
theorem phi280 : Nat.totient 280 = 96 := step (p := 2) (m := 140) (by decide +kernel) (by decide) phi140 (by decide +kernel)
end GoldbachEnergy
