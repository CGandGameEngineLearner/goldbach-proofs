import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_53
import TotientGrid_L4_54
import TotientGrid_L5_21
import TotientGrid_L5_42
import TotientGrid_L5_43
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1488 : Nat.totient 1488 = 480 := step (p := 2) (m := 744) (by decide +kernel) (by decide) phi744 (by decide +kernel)
theorem grid746x748 : Covered 746 748 := pair cell746 cell747
theorem cell748 : Covered 748 749 := singleton (i := 748) (by rw [show 2*748 = 1496 by decide, phi1496]; decide +kernel)
theorem phi1500 : Nat.totient 1500 = 400 := step (p := 2) (m := 750) (by decide +kernel) (by decide) phi750 (by decide +kernel)
theorem phi1504 : Nat.totient 1504 = 736 := step (p := 2) (m := 752) (by decide +kernel) (by decide) phi752 (by decide +kernel)
theorem grid753x755 : Covered 753 755 := pair cell753 cell754
theorem phi1520 : Nat.totient 1520 = 576 := step (p := 2) (m := 760) (by decide +kernel) (by decide) phi760 (by decide +kernel)
theorem grid762x764 : Covered 762 764 := pair cell762 cell763
end GoldbachEnergy
