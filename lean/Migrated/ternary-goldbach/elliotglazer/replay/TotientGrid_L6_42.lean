import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_63
import TotientGrid_L4_64
import TotientGrid_L5_25
import TotientGrid_L5_51
import TotientGrid_L5_52
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1776 : Nat.totient 1776 = 576 := step (p := 2) (m := 888) (by decide +kernel) (by decide) phi888 (by decide +kernel)
theorem phi1782 : Nat.totient 1782 = 540 := step (p := 2) (m := 891) (by decide +kernel) (by decide) phi891 (by decide +kernel)
theorem grid892x894 : Covered 892 894 := pair cell892 cell893
theorem grid894x896 : Covered 894 896 := pair cell894 cell895
theorem grid901x903 : Covered 901 903 := pair cell901 cell902
theorem cell904 : Covered 904 905 := singleton (i := 904) (by rw [show 2*904 = 1808 by decide, phi1808]; decide +kernel)
theorem grid905x907 : Covered 905 907 := pair cell905 cell906
theorem grid908x910 : Covered 908 910 := pair cell908 cell909
end GoldbachEnergy
