import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_32
import TotientGrid_L3_62
import TotientGrid_L3_63
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell895 : Covered 895 896 := singleton (i := 895) (by rw [show 2*895 = 1790 by decide, phi1790]; decide +kernel)
theorem phi1794 : Nat.totient 1794 = 528 := step (p := 2) (m := 897) (by decide +kernel) (by decide) phi897 (by decide +kernel)
theorem cell898 : Covered 898 899 := singleton (i := 898) (by rw [show 2*898 = 1796 by decide, phi1796]; decide +kernel)
theorem cell899 : Covered 899 900 := singleton (i := 899) (by rw [show 2*899 = 1798 by decide, phi1798]; decide +kernel)
theorem cell901 : Covered 901 902 := singleton (i := 901) (by rw [show 2*901 = 1802 by decide, phi1802]; decide +kernel)
theorem phi1804 : Nat.totient 1804 = 800 := step (p := 2) (m := 902) (by decide +kernel) (by decide) phi902 (by decide +kernel)
theorem phi1806 : Nat.totient 1806 = 504 := step (p := 2) (m := 903) (by decide +kernel) (by decide) phi903 (by decide +kernel)
theorem cell905 : Covered 905 906 := singleton (i := 905) (by rw [show 2*905 = 1810 by decide, phi1810]; decide +kernel)
end GoldbachEnergy
