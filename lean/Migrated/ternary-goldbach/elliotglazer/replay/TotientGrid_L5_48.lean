import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_30
import TotientGrid_L4_60
import TotientGrid_L4_61
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell845 : Covered 845 846 := singleton (i := 845) (by rw [show 2*845 = 1690 by decide, phi1690]; decide +kernel)
theorem phi1692 : Nat.totient 1692 = 552 := step (p := 2) (m := 846) (by decide +kernel) (by decide) phi846 (by decide +kernel)
theorem cell847 : Covered 847 848 := singleton (i := 847) (by rw [show 2*847 = 1694 by decide, phi1694]; decide +kernel)
theorem phi1700 : Nat.totient 1700 = 640 := step (p := 2) (m := 850) (by decide +kernel) (by decide) phi850 (by decide +kernel)
theorem phi1704 : Nat.totient 1704 = 560 := step (p := 2) (m := 852) (by decide +kernel) (by decide) phi852 (by decide +kernel)
theorem cell854 : Covered 854 855 := singleton (i := 854) (by rw [show 2*854 = 1708 by decide, phi1708]; decide +kernel)
theorem phi1710 : Nat.totient 1710 = 432 := step (p := 2) (m := 855) (by decide +kernel) (by decide) phi855 (by decide +kernel)
theorem phi1712 : Nat.totient 1712 = 848 := step (p := 2) (m := 856) (by decide +kernel) (by decide) phi856 (by decide +kernel)
end GoldbachEnergy
