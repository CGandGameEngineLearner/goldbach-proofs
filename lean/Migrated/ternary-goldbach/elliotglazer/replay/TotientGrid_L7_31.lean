import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_62
import TotientGrid_L5_51
import TotientGrid_L6_19
import TotientGrid_L6_20
import TotientGrid_L6_41
import TotientGrid_L6_42
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1760 : Nat.totient 1760 = 640 := step (p := 2) (m := 880) (by decide +kernel) (by decide) phi880 (by decide +kernel)
theorem cell882 : Covered 882 883 := singleton (i := 882) (by rw [show 2*882 = 1764 by decide, phi1764]; decide +kernel)
theorem grid883x885 : Covered 883 885 := pair cell883 cell884
theorem cell888 : Covered 888 889 := singleton (i := 888) (by rw [show 2*888 = 1776 by decide, phi1776]; decide +kernel)
theorem cell891 : Covered 891 892 := singleton (i := 891) (by rw [show 2*891 = 1782 by decide, phi1782]; decide +kernel)
theorem grid892x896 : Covered 892 896 := pair grid892x894 grid894x896
theorem phi1800 : Nat.totient 1800 = 480 := step (p := 2) (m := 900) (by decide +kernel) (by decide) phi900 (by decide +kernel)
theorem grid903x905 : Covered 903 905 := pair cell903 cell904
end GoldbachEnergy
