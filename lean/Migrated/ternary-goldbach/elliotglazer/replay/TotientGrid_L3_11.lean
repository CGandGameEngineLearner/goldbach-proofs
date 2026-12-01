import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_2
import TotientGrid_L2_3
import TotientGrid_L2_4
import TotientGrid_L2_7
import TotientGrid_L2_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi284 : Nat.totient 284 = 140 := step (p := 2) (m := 142) (by decide +kernel) (by decide) phi142 (by decide +kernel)
theorem phi286 : Nat.totient 286 = 120 := step (p := 2) (m := 143) (by decide +kernel) (by decide) phi143 (by decide +kernel)
theorem phi290 : Nat.totient 290 = 112 := step (p := 2) (m := 145) (by decide +kernel) (by decide) phi145 (by decide +kernel)
theorem phi292 : Nat.totient 292 = 144 := step (p := 2) (m := 146) (by decide +kernel) (by decide) phi146 (by decide +kernel)
theorem phi147 : Nat.totient 147 = 84 := step (p := 3) (m := 49) (by decide +kernel) (by decide) phi49 (by decide +kernel)
theorem cell149 : Covered 149 150 := singleton (i := 149) (by rw [show 2*149 = 298 by decide, phi298]; decide +kernel)
theorem cell151 : Covered 151 152 := singleton (i := 151) (by rw [show 2*151 = 302 by decide, phi302]; decide +kernel)
theorem phi153 : Nat.totient 153 = 96 := step (p := 3) (m := 51) (by decide +kernel) (by decide) phi51 (by decide +kernel)
end GoldbachEnergy
