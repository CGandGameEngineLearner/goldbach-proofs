import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_20
import TotientGrid_L3_30
import TotientGrid_L3_58
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi819 : Nat.totient 819 = 432 := step (p := 3) (m := 273) (by decide +kernel) (by decide) phi273 (by decide +kernel)
theorem phi1644 : Nat.totient 1644 = 544 := step (p := 2) (m := 822) (by decide +kernel) (by decide) phi822 (by decide +kernel)
theorem phi825 : Nat.totient 825 = 400 := step (p := 3) (m := 275) (by decide +kernel) (by decide) phi275 (by decide +kernel)
theorem phi1652 : Nat.totient 1652 = 696 := step (p := 2) (m := 826) (by decide +kernel) (by decide) phi826 (by decide +kernel)
theorem phi1660 : Nat.totient 1660 = 656 := step (p := 2) (m := 830) (by decide +kernel) (by decide) phi830 (by decide +kernel)
theorem cell831 : Covered 831 832 := singleton (i := 831) (by rw [show 2*831 = 1662 by decide, phi1662]; decide +kernel)
theorem phi1666 : Nat.totient 1666 = 672 := step (p := 2) (m := 833) (by decide +kernel) (by decide) phi833 (by decide +kernel)
theorem phi1668 : Nat.totient 1668 = 552 := step (p := 2) (m := 834) (by decide +kernel) (by decide) phi834 (by decide +kernel)
end GoldbachEnergy
