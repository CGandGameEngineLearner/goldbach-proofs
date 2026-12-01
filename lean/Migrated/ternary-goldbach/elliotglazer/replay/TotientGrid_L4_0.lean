import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_0
import TotientGrid_L3_0
import TotientGrid_L3_1
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1x3 : Covered 1 3 := pair cell1 cell2
theorem cell4 : Covered 4 5 := singleton (i := 4) (by rw [show 2*4 = 8 by decide, phi8]; decide +kernel)
theorem cell6 : Covered 6 7 := singleton (i := 6) (by rw [show 2*6 = 12 by decide, phi12]; decide +kernel)
theorem phi16 : Nat.totient 16 = 8 := step (p := 2) (m := 8) (by decide +kernel) (by decide) phi8 (by decide +kernel)
theorem cell9 : Covered 9 10 := singleton (i := 9) (by rw [show 2*9 = 18 by decide, phi18]; decide +kernel)
theorem cell10 : Covered 10 11 := singleton (i := 10) (by rw [show 2*10 = 20 by decide, phi20]; decide +kernel)
theorem phi24 : Nat.totient 24 = 8 := step (p := 2) (m := 12) (by decide +kernel) (by decide) phi12 (by decide +kernel)
theorem cell14 : Covered 14 15 := singleton (i := 14) (by rw [show 2*14 = 28 by decide, phi28]; decide +kernel)
end GoldbachEnergy
