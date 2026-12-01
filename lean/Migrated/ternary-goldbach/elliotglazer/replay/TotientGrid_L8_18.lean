import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_49
import TotientGrid_L4_49
import TotientGrid_L4_50
import TotientGrid_L6_32
import TotientGrid_L6_33
import TotientGrid_L7_11
import TotientGrid_L7_23
import TotientGrid_L7_24
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid688x691 : Covered 688 691 := pair cell688 grid689x691
theorem grid691x695 : Covered 691 695 := pair grid691x693 grid693x695
theorem grid695x697 : Covered 695 697 := pair cell695 cell696
theorem grid700x702 : Covered 700 702 := pair cell700 cell701
theorem grid702x704 : Covered 702 704 := pair cell702 cell703
theorem phi1408 : Nat.totient 1408 = 640 := step (p := 2) (m := 704) (by decide +kernel) (by decide) phi704 (by decide +kernel)
theorem grid706x709 : Covered 706 709 := pair cell706 grid707x709
theorem grid709x713 : Covered 709 713 := pair grid709x711 grid711x713
end GoldbachEnergy
