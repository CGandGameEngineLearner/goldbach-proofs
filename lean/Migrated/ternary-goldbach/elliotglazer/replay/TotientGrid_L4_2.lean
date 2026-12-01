import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_1
import TotientGrid_L3_2
import TotientGrid_L3_3
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi56 : Nat.totient 56 = 24 := step (p := 2) (m := 28) (by decide +kernel) (by decide) phi28 (by decide +kernel)
theorem phi60 : Nat.totient 60 = 16 := step (p := 2) (m := 30) (by decide +kernel) (by decide) phi30 (by decide +kernel)
theorem cell33 : Covered 33 34 := singleton (i := 33) (by rw [show 2*33 = 66 by decide, phi66]; decide +kernel)
theorem cell34 : Covered 34 35 := singleton (i := 34) (by rw [show 2*34 = 68 by decide, phi68]; decide +kernel)
theorem cell35 : Covered 35 36 := singleton (i := 35) (by rw [show 2*35 = 70 by decide, phi70]; decide +kernel)
theorem cell38 : Covered 38 39 := singleton (i := 38) (by rw [show 2*38 = 76 by decide, phi76]; decide +kernel)
theorem cell39 : Covered 39 40 := singleton (i := 39) (by rw [show 2*39 = 78 by decide, phi78]; decide +kernel)
theorem phi84 : Nat.totient 84 = 24 := step (p := 2) (m := 42) (by decide +kernel) (by decide) phi42 (by decide +kernel)
end GoldbachEnergy
