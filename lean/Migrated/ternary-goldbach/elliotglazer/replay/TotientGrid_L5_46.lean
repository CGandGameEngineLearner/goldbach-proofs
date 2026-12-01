import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_29
import TotientGrid_L4_58
import TotientGrid_L4_59
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1624 : Nat.totient 1624 = 672 := step (p := 2) (m := 812) (by decide +kernel) (by decide) phi812 (by decide +kernel)
theorem cell814 : Covered 814 815 := singleton (i := 814) (by rw [show 2*814 = 1628 by decide, phi1628]; decide +kernel)
theorem grid817x819 : Covered 817 819 := pair cell817 cell818
theorem phi1638 : Nat.totient 1638 = 432 := step (p := 2) (m := 819) (by decide +kernel) (by decide) phi819 (by decide +kernel)
theorem phi1640 : Nat.totient 1640 = 640 := step (p := 2) (m := 820) (by decide +kernel) (by decide) phi820 (by decide +kernel)
theorem cell822 : Covered 822 823 := singleton (i := 822) (by rw [show 2*822 = 1644 by decide, phi1644]; decide +kernel)
theorem phi1648 : Nat.totient 1648 = 816 := step (p := 2) (m := 824) (by decide +kernel) (by decide) phi824 (by decide +kernel)
theorem phi1650 : Nat.totient 1650 = 400 := step (p := 2) (m := 825) (by decide +kernel) (by decide) phi825 (by decide +kernel)
end GoldbachEnergy
