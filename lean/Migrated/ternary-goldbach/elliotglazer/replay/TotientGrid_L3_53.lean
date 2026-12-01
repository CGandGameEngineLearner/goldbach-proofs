import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_12
import TotientGrid_L2_13
import TotientGrid_L2_18
import TotientGrid_L2_35
import TotientGrid_L2_36
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi747 : Nat.totient 747 = 492 := step (p := 3) (m := 249) (by decide +kernel) (by decide) phi249 (by decide +kernel)
theorem phi1498 : Nat.totient 1498 = 636 := step (p := 2) (m := 749) (by decide +kernel) (by decide) phi749 (by decide +kernel)
theorem cell751 : Covered 751 752 := singleton (i := 751) (by rw [show 2*751 = 1502 by decide, phi1502]; decide +kernel)
theorem phi1506 : Nat.totient 1506 = 500 := step (p := 2) (m := 753) (by decide +kernel) (by decide) phi753 (by decide +kernel)
theorem phi1510 : Nat.totient 1510 = 600 := step (p := 2) (m := 755) (by decide +kernel) (by decide) phi755 (by decide +kernel)
theorem cell757 : Covered 757 758 := singleton (i := 757) (by rw [show 2*757 = 1514 by decide, phi1514]; decide +kernel)
theorem phi1516 : Nat.totient 1516 = 756 := step (p := 2) (m := 758) (by decide +kernel) (by decide) phi758 (by decide +kernel)
theorem phi759 : Nat.totient 759 = 440 := step (p := 3) (m := 253) (by decide +kernel) (by decide) phi253 (by decide +kernel)
end GoldbachEnergy
