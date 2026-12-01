import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_14
import TotientGrid_L2_21
import TotientGrid_L2_40
import TotientGrid_L2_41
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi867 : Nat.totient 867 = 544 := step (p := 3) (m := 289) (by decide +kernel) (by decide) phi289 (by decide +kernel)
theorem phi1738 : Nat.totient 1738 = 780 := step (p := 2) (m := 869) (by decide +kernel) (by decide) phi869 (by decide +kernel)
theorem phi1742 : Nat.totient 1742 = 792 := step (p := 2) (m := 871) (by decide +kernel) (by decide) phi871 (by decide +kernel)
theorem phi873 : Nat.totient 873 = 576 := step (p := 3) (m := 291) (by decide +kernel) (by decide) phi291 (by decide +kernel)
theorem cell877 : Covered 877 878 := singleton (i := 877) (by rw [show 2*877 = 1754 by decide, phi1754]; decide +kernel)
theorem phi1756 : Nat.totient 1756 = 876 := step (p := 2) (m := 878) (by decide +kernel) (by decide) phi878 (by decide +kernel)
theorem phi1758 : Nat.totient 1758 = 584 := step (p := 2) (m := 879) (by decide +kernel) (by decide) phi879 (by decide +kernel)
theorem cell881 : Covered 881 882 := singleton (i := 881) (by rw [show 2*881 = 1762 by decide, phi1762]; decide +kernel)
end GoldbachEnergy
