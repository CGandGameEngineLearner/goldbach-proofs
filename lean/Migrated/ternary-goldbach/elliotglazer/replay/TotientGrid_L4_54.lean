import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_19
import TotientGrid_L3_27
import TotientGrid_L3_28
import TotientGrid_L3_53
import TotientGrid_L3_54
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell755 : Covered 755 756 := singleton (i := 755) (by rw [show 2*755 = 1510 by decide, phi1510]; decide +kernel)
theorem cell758 : Covered 758 759 := singleton (i := 758) (by rw [show 2*758 = 1516 by decide, phi1516]; decide +kernel)
theorem phi1518 : Nat.totient 1518 = 440 := step (p := 2) (m := 759) (by decide +kernel) (by decide) phi759 (by decide +kernel)
theorem phi1524 : Nat.totient 1524 = 504 := step (p := 2) (m := 762) (by decide +kernel) (by decide) phi762 (by decide +kernel)
theorem cell763 : Covered 763 764 := singleton (i := 763) (by rw [show 2*763 = 1526 by decide, phi1526]; decide +kernel)
theorem phi1528 : Nat.totient 1528 = 760 := step (p := 2) (m := 764) (by decide +kernel) (by decide) phi764 (by decide +kernel)
theorem phi765 : Nat.totient 765 = 384 := step (p := 3) (m := 255) (by decide +kernel) (by decide) phi255 (by decide +kernel)
theorem cell766 : Covered 766 767 := singleton (i := 766) (by rw [show 2*766 = 1532 by decide, phi1532]; decide +kernel)
end GoldbachEnergy
