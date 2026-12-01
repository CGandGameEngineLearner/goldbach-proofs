import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_57
import TotientGrid_L3_58
import TotientGrid_L4_58
import TotientGrid_L6_18
import TotientGrid_L6_38
import TotientGrid_L6_39
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid808x810 : Covered 808 810 := pair cell808 cell809
theorem phi1620 : Nat.totient 1620 = 432 := step (p := 2) (m := 810) (by decide +kernel) (by decide) phi810 (by decide +kernel)
theorem grid812x814 : Covered 812 814 := pair cell812 cell813
theorem phi1632 : Nat.totient 1632 = 512 := step (p := 2) (m := 816) (by decide +kernel) (by decide) phi816 (by decide +kernel)
theorem grid819x821 : Covered 819 821 := pair cell819 cell820
theorem grid823x825 : Covered 823 825 := pair cell823 cell824
theorem grid825x828 : Covered 825 828 := pair cell825 grid826x828
theorem cell828 : Covered 828 829 := singleton (i := 828) (by rw [show 2*828 = 1656 by decide, phi1656]; decide +kernel)
end GoldbachEnergy
