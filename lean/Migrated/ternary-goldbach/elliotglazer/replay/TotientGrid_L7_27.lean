import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_57
import TotientGrid_L5_44
import TotientGrid_L6_17
import TotientGrid_L6_36
import TotientGrid_L6_37
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid775x777 : Covered 775 777 := pair cell775 cell776
theorem cell780 : Covered 780 781 := singleton (i := 780) (by rw [show 2*780 = 1560 by decide, phi1560]; decide +kernel)
theorem grid782x784 : Covered 782 784 := pair cell782 cell783
theorem phi1568 : Nat.totient 1568 = 672 := step (p := 2) (m := 784) (by decide +kernel) (by decide) phi784 (by decide +kernel)
theorem grid788x791 : Covered 788 791 := pair cell788 grid789x791
theorem phi1584 : Nat.totient 1584 = 480 := step (p := 2) (m := 792) (by decide +kernel) (by decide) phi792 (by decide +kernel)
theorem grid793x796 : Covered 793 796 := pair cell793 grid794x796
theorem grid803x805 : Covered 803 805 := pair cell803 cell804
end GoldbachEnergy
