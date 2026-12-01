import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_16
import TotientGrid_L1_17
import TotientGrid_L1_2
import TotientGrid_L1_3
import TotientGrid_L1_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1514 : Nat.totient 1514 = 756 := step (p := 2) (m := 757) (by decide +kernel) (by decide) phi757 (by decide +kernel)
theorem phi1522 : Nat.totient 1522 = 760 := step (p := 2) (m := 761) (by decide +kernel) (by decide) phi761 (by decide +kernel)
theorem phi763 : Nat.totient 763 = 648 := step (p := 7) (m := 109) (by decide +kernel) (by decide) phi109 (by decide +kernel)
theorem phi767 : Nat.totient 767 = 696 := step (p := 13) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem phi1538 : Nat.totient 1538 = 768 := step (p := 2) (m := 769) (by decide +kernel) (by decide) phi769 (by decide +kernel)
theorem phi771 : Nat.totient 771 = 512 := step (p := 3) (m := 257) (by decide +kernel) (by decide) phi257 (by decide +kernel)
theorem phi1546 : Nat.totient 1546 = 772 := step (p := 2) (m := 773) (by decide +kernel) (by decide) phi773 (by decide +kernel)
theorem phi779 : Nat.totient 779 = 720 := step (p := 19) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
end GoldbachEnergy
