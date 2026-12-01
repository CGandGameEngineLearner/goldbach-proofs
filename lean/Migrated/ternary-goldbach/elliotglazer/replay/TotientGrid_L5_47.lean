import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_30
import TotientGrid_L4_59
import TotientGrid_L4_60
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell826 : Covered 826 827 := singleton (i := 826) (by rw [show 2*826 = 1652 by decide, phi1652]; decide +kernel)
theorem cell830 : Covered 830 831 := singleton (i := 830) (by rw [show 2*830 = 1660 by decide, phi1660]; decide +kernel)
theorem cell833 : Covered 833 834 := singleton (i := 833) (by rw [show 2*833 = 1666 by decide, phi1666]; decide +kernel)
theorem cell834 : Covered 834 835 := singleton (i := 834) (by rw [show 2*834 = 1668 by decide, phi1668]; decide +kernel)
theorem phi1672 : Nat.totient 1672 = 720 := step (p := 2) (m := 836) (by decide +kernel) (by decide) phi836 (by decide +kernel)
theorem phi1674 : Nat.totient 1674 = 540 := step (p := 2) (m := 837) (by decide +kernel) (by decide) phi837 (by decide +kernel)
theorem grid841x843 : Covered 841 843 := pair cell841 cell842
theorem cell844 : Covered 844 845 := singleton (i := 844) (by rw [show 2*844 = 1688 by decide, phi1688]; decide +kernel)
end GoldbachEnergy
