import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell2 : Covered 2 3 := singleton (i := 2) (by rw [show 2*2 = 4 by decide, phi4]; decide +kernel)
theorem cell3 : Covered 3 4 := singleton (i := 3) (by rw [show 2*3 = 6 by decide, phi6]; decide +kernel)
theorem phi8 : Nat.totient 8 = 4 := step (p := 2) (m := 4) (by decide +kernel) (by decide) phi4 (by decide +kernel)
theorem cell5 : Covered 5 6 := singleton (i := 5) (by rw [show 2*5 = 10 by decide, phi10]; decide +kernel)
theorem phi12 : Nat.totient 12 = 4 := step (p := 2) (m := 6) (by decide +kernel) (by decide) phi6 (by decide +kernel)
theorem cell7 : Covered 7 8 := singleton (i := 7) (by rw [show 2*7 = 14 by decide, phi14]; decide +kernel)
theorem phi18 : Nat.totient 18 = 6 := step (p := 2) (m := 9) (by decide +kernel) (by decide) phi9 (by decide +kernel)
theorem phi20 : Nat.totient 20 = 8 := step (p := 2) (m := 10) (by decide +kernel) (by decide) phi10 (by decide +kernel)
end GoldbachEnergy
