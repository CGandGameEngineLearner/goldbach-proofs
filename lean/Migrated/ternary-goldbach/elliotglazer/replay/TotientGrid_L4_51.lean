import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_26
import TotientGrid_L3_50
import TotientGrid_L3_51
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1422 : Nat.totient 1422 = 468 := step (p := 2) (m := 711) (by decide +kernel) (by decide) phi711 (by decide +kernel)
theorem cell713 : Covered 713 714 := singleton (i := 713) (by rw [show 2*713 = 1426 by decide, phi1426]; decide +kernel)
theorem phi1430 : Nat.totient 1430 = 480 := step (p := 2) (m := 715) (by decide +kernel) (by decide) phi715 (by decide +kernel)
theorem phi1432 : Nat.totient 1432 = 712 := step (p := 2) (m := 716) (by decide +kernel) (by decide) phi716 (by decide +kernel)
theorem cell717 : Covered 717 718 := singleton (i := 717) (by rw [show 2*717 = 1434 by decide, phi1434]; decide +kernel)
theorem cell718 : Covered 718 719 := singleton (i := 718) (by rw [show 2*718 = 1436 by decide, phi1436]; decide +kernel)
theorem cell721 : Covered 721 722 := singleton (i := 721) (by rw [show 2*721 = 1442 by decide, phi1442]; decide +kernel)
theorem phi1444 : Nat.totient 1444 = 684 := step (p := 2) (m := 722) (by decide +kernel) (by decide) phi722 (by decide +kernel)
end GoldbachEnergy
