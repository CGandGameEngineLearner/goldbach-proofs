import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_21
import TotientGrid_L3_31
import TotientGrid_L3_59
import TotientGrid_L3_60
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1694 : Nat.totient 1694 = 660 := step (p := 2) (m := 847) (by decide +kernel) (by decide) phi847 (by decide +kernel)
theorem cell849 : Covered 849 850 := singleton (i := 849) (by rw [show 2*849 = 1698 by decide, phi1698]; decide +kernel)
theorem cell851 : Covered 851 852 := singleton (i := 851) (by rw [show 2*851 = 1702 by decide, phi1702]; decide +kernel)
theorem phi1708 : Nat.totient 1708 = 720 := step (p := 2) (m := 854) (by decide +kernel) (by decide) phi854 (by decide +kernel)
theorem phi855 : Nat.totient 855 = 432 := step (p := 3) (m := 285) (by decide +kernel) (by decide) phi285 (by decide +kernel)
theorem phi1722 : Nat.totient 1722 = 480 := step (p := 2) (m := 861) (by decide +kernel) (by decide) phi861 (by decide +kernel)
theorem cell862 : Covered 862 863 := singleton (i := 862) (by rw [show 2*862 = 1724 by decide, phi1724]; decide +kernel)
theorem cell865 : Covered 865 866 := singleton (i := 865) (by rw [show 2*865 = 1730 by decide, phi1730]; decide +kernel)
end GoldbachEnergy
