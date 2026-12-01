import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_1
import TotientGrid_L4_0
import TotientGrid_L4_1
import TotientGrid_L5_0
import TotientGrid_L5_1
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1x5 : Covered 1 5 := pair grid1x3 grid3x5
theorem grid8x10 : Covered 8 10 := pair cell8 cell9
theorem grid12x14 : Covered 12 14 := pair cell12 cell13
theorem cell16 : Covered 16 17 := singleton (i := 16) (by rw [show 2*16 = 32 by decide, phi32]; decide +kernel)
theorem grid17x19 : Covered 17 19 := pair cell17 cell18
theorem grid19x21 : Covered 19 21 := pair cell19 cell20
theorem cell24 : Covered 24 25 := singleton (i := 24) (by rw [show 2*24 = 48 by decide, phi48]; decide +kernel)
theorem grid26x28 : Covered 26 28 := pair cell26 cell27
end GoldbachEnergy
