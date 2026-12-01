import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_0
import TotientGrid_L3_2
import TotientGrid_L4_1
import TotientGrid_L5_0
import TotientGrid_L5_1
import TotientGrid_L6_0
import TotientGrid_L6_1
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid7x10 : Covered 7 10 := pair cell7 grid8x10
theorem grid10x14 : Covered 10 14 := pair grid10x12 grid12x14
theorem grid16x19 : Covered 16 19 := pair cell16 grid17x19
theorem grid19x23 : Covered 19 23 := pair grid19x21 grid21x23
theorem grid23x25 : Covered 23 25 := pair cell23 cell24
theorem grid25x28 : Covered 25 28 := pair cell25 grid26x28
theorem grid28x32 : Covered 28 32 := pair grid28x30 grid30x32
theorem cell32 : Covered 32 33 := singleton (i := 32) (by rw [show 2*32 = 64 by decide, phi64]; decide +kernel)
end GoldbachEnergy
