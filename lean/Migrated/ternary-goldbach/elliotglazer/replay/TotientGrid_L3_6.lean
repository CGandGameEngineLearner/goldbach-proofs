import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_1
import TotientGrid_L2_2
import TotientGrid_L2_4
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi148 : Nat.totient 148 = 72 := step (p := 2) (m := 74) (by decide +kernel) (by decide) phi74 (by decide +kernel)
theorem phi75 : Nat.totient 75 = 40 := step (p := 3) (m := 25) (by decide +kernel) (by decide) phi25 (by decide +kernel)
theorem phi154 : Nat.totient 154 = 60 := step (p := 2) (m := 77) (by decide +kernel) (by decide) phi77 (by decide +kernel)
theorem cell79 : Covered 79 80 := singleton (i := 79) (by rw [show 2*79 = 158 by decide, phi158]; decide +kernel)
theorem phi164 : Nat.totient 164 = 80 := step (p := 2) (m := 82) (by decide +kernel) (by decide) phi82 (by decide +kernel)
theorem cell83 : Covered 83 84 := singleton (i := 83) (by rw [show 2*83 = 166 by decide, phi166]; decide +kernel)
theorem phi170 : Nat.totient 170 = 64 := step (p := 2) (m := 85) (by decide +kernel) (by decide) phi85 (by decide +kernel)
theorem phi172 : Nat.totient 172 = 84 := step (p := 2) (m := 86) (by decide +kernel) (by decide) phi86 (by decide +kernel)
end GoldbachEnergy
