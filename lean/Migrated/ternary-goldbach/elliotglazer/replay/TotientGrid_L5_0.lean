import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_0
import TotientGrid_L3_1
import TotientGrid_L4_0
import TotientGrid_L4_1
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid3x5 : Covered 3 5 := pair cell3 cell4
theorem grid5x7 : Covered 5 7 := pair cell5 cell6
theorem cell8 : Covered 8 9 := singleton (i := 8) (by rw [show 2*8 = 16 by decide, phi16]; decide +kernel)
theorem grid10x12 : Covered 10 12 := pair cell10 cell11
theorem cell12 : Covered 12 13 := singleton (i := 12) (by rw [show 2*12 = 24 by decide, phi24]; decide +kernel)
theorem grid14x16 : Covered 14 16 := pair cell14 cell15
theorem phi32 : Nat.totient 32 = 16 := step (p := 2) (m := 16) (by decide +kernel) (by decide) phi16 (by decide +kernel)
theorem cell18 : Covered 18 19 := singleton (i := 18) (by rw [show 2*18 = 36 by decide, phi36]; decide +kernel)
end GoldbachEnergy
