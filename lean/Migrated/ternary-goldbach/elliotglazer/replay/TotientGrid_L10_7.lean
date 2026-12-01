import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_39
import TotientGrid_L5_30
import TotientGrid_L5_34
import TotientGrid_L6_25
import TotientGrid_L8_14
import TotientGrid_L8_15
import TotientGrid_L9_10
import TotientGrid_L9_11
import TotientGrid_L9_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid537x541 : Covered 537 541 := pair grid537x539 grid539x541
theorem grid543x546 : Covered 543 546 := pair cell543 grid544x546
theorem grid546x555 : Covered 546 555 := pair grid546x550 grid550x555
theorem grid559x564 : Covered 559 564 := pair grid559x561 grid561x564
theorem grid564x573 : Covered 564 573 := pair grid564x568 grid568x573
theorem cell576 : Covered 576 577 := singleton (i := 576) (by rw [show 2*576 = 1152 by decide, phi1152]; decide +kernel)
theorem grid583x592 : Covered 583 592 := pair grid583x587 grid587x592
theorem grid598x601 : Covered 598 601 := pair cell598 grid599x601
end GoldbachEnergy
