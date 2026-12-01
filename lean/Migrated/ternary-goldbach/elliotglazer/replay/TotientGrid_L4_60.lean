import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_21
import TotientGrid_L3_30
import TotientGrid_L3_58
import TotientGrid_L3_59
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell835 : Covered 835 836 := singleton (i := 835) (by rw [show 2*835 = 1670 by decide, phi1670]; decide +kernel)
theorem phi837 : Nat.totient 837 = 540 := step (p := 3) (m := 279) (by decide +kernel) (by decide) phi279 (by decide +kernel)
theorem cell838 : Covered 838 839 := singleton (i := 838) (by rw [show 2*838 = 1676 by decide, phi1676]; decide +kernel)
theorem cell841 : Covered 841 842 := singleton (i := 841) (by rw [show 2*841 = 1682 by decide, phi1682]; decide +kernel)
theorem cell842 : Covered 842 843 := singleton (i := 842) (by rw [show 2*842 = 1684 by decide, phi1684]; decide +kernel)
theorem cell843 : Covered 843 844 := singleton (i := 843) (by rw [show 2*843 = 1686 by decide, phi1686]; decide +kernel)
theorem phi1688 : Nat.totient 1688 = 840 := step (p := 2) (m := 844) (by decide +kernel) (by decide) phi844 (by decide +kernel)
theorem phi1690 : Nat.totient 1690 = 624 := step (p := 2) (m := 845) (by decide +kernel) (by decide) phi845 (by decide +kernel)
end GoldbachEnergy
