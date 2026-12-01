import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_21
import TotientGrid_L2_39
import TotientGrid_L2_40
import TotientGrid_L2_6
import TotientGrid_L2_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell839 : Covered 839 840 := singleton (i := 839) (by rw [show 2*839 = 1678 by decide, phi1678]; decide +kernel)
theorem phi1682 : Nat.totient 1682 = 812 := step (p := 2) (m := 841) (by decide +kernel) (by decide) phi841 (by decide +kernel)
theorem phi1684 : Nat.totient 1684 = 840 := step (p := 2) (m := 842) (by decide +kernel) (by decide) phi842 (by decide +kernel)
theorem phi1686 : Nat.totient 1686 = 560 := step (p := 2) (m := 843) (by decide +kernel) (by decide) phi843 (by decide +kernel)
theorem phi845 : Nat.totient 845 = 624 := step (p := 5) (m := 169) (by decide +kernel) (by decide) phi169 (by decide +kernel)
theorem phi847 : Nat.totient 847 = 660 := step (p := 7) (m := 121) (by decide +kernel) (by decide) phi121 (by decide +kernel)
theorem phi1698 : Nat.totient 1698 = 564 := step (p := 2) (m := 849) (by decide +kernel) (by decide) phi849 (by decide +kernel)
theorem phi1702 : Nat.totient 1702 = 792 := step (p := 2) (m := 851) (by decide +kernel) (by decide) phi851 (by decide +kernel)
end GoldbachEnergy
