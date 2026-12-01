import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_39
import TotientGrid_L4_40
import TotientGrid_L7_18
import TotientGrid_L7_19
import TotientGrid_L7_20
import TotientGrid_L8_14
import TotientGrid_L8_15
import TotientGrid_L8_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid544x546 : Covered 544 546 := pair cell544 cell545
theorem grid550x555 : Covered 550 555 := pair grid550x552 grid552x555
theorem grid559x561 : Covered 559 561 := pair cell559 cell560
theorem grid564x568 : Covered 564 568 := pair grid564x566 grid566x568
theorem grid568x573 : Covered 568 573 := pair grid568x570 grid570x573
theorem phi1152 : Nat.totient 1152 = 384 := step (p := 2) (m := 576) (by decide +kernel) (by decide) phi576 (by decide +kernel)
theorem grid587x592 : Covered 587 592 := pair grid587x589 grid589x592
theorem grid592x596 : Covered 592 596 := pair grid592x594 grid594x596
end GoldbachEnergy
