import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_57
import TotientGrid_L5_42
import TotientGrid_L6_36
import TotientGrid_L7_27
import TotientGrid_L8_19
import TotientGrid_L8_21
import TotientGrid_L9_14
import TotientGrid_L9_15
import TotientGrid_L9_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid746x755 : Covered 746 755 := pair grid746x750 grid750x755
theorem grid755x759 : Covered 755 759 := pair grid755x757 grid757x759
theorem phi1536 : Nat.totient 1536 = 512 := step (p := 2) (m := 768) (by decide +kernel) (by decide) phi768 (by decide +kernel)
theorem grid777x782 : Covered 777 782 := pair grid777x779 grid779x782
theorem grid782x786 : Covered 782 786 := pair grid782x784 grid784x786
theorem grid791x796 : Covered 791 796 := pair grid791x793 grid793x796
theorem grid799x801 : Covered 799 801 := pair cell799 cell800
theorem grid801x810 : Covered 801 810 := pair grid801x805 grid805x810
end GoldbachEnergy
