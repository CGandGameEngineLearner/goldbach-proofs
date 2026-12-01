import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_26
import TotientGrid_L3_49
import TotientGrid_L3_50
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell697 : Covered 697 698 := singleton (i := 697) (by rw [show 2*697 = 1394 by decide, phi1394]; decide +kernel)
theorem cell698 : Covered 698 699 := singleton (i := 698) (by rw [show 2*698 = 1396 by decide, phi1396]; decide +kernel)
theorem cell699 : Covered 699 700 := singleton (i := 699) (by rw [show 2*699 = 1398 by decide, phi1398]; decide +kernel)
theorem cell703 : Covered 703 704 := singleton (i := 703) (by rw [show 2*703 = 1406 by decide, phi1406]; decide +kernel)
theorem phi1410 : Nat.totient 1410 = 368 := step (p := 2) (m := 705) (by decide +kernel) (by decide) phi705 (by decide +kernel)
theorem cell706 : Covered 706 707 := singleton (i := 706) (by rw [show 2*706 = 1412 by decide, phi1412]; decide +kernel)
theorem cell707 : Covered 707 708 := singleton (i := 707) (by rw [show 2*707 = 1414 by decide, phi1414]; decide +kernel)
theorem phi1420 : Nat.totient 1420 = 560 := step (p := 2) (m := 710) (by decide +kernel) (by decide) phi710 (by decide +kernel)
end GoldbachEnergy
