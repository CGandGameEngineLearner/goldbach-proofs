import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_0
import TotientGrid_L2_1
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell11 : Covered 11 12 := singleton (i := 11) (by rw [show 2*11 = 22 by decide, phi22]; decide +kernel)
theorem cell13 : Covered 13 14 := singleton (i := 13) (by rw [show 2*13 = 26 by decide, phi26]; decide +kernel)
theorem phi28 : Nat.totient 28 = 12 := step (p := 2) (m := 14) (by decide +kernel) (by decide) phi14 (by decide +kernel)
theorem phi30 : Nat.totient 30 = 8 := step (p := 2) (m := 15) (by decide +kernel) (by decide) phi15 (by decide +kernel)
theorem cell17 : Covered 17 18 := singleton (i := 17) (by rw [show 2*17 = 34 by decide, phi34]; decide +kernel)
theorem cell19 : Covered 19 20 := singleton (i := 19) (by rw [show 2*19 = 38 by decide, phi38]; decide +kernel)
theorem phi42 : Nat.totient 42 = 12 := step (p := 2) (m := 21) (by decide +kernel) (by decide) phi21 (by decide +kernel)
theorem phi44 : Nat.totient 44 = 20 := step (p := 2) (m := 22) (by decide +kernel) (by decide) phi22 (by decide +kernel)
end GoldbachEnergy
