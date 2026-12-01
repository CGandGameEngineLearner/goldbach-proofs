import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_23
import TotientGrid_L4_46
import TotientGrid_L4_47
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell645 : Covered 645 646 := singleton (i := 645) (by rw [show 2*645 = 1290 by decide, phi1290]; decide +kernel)
theorem cell646 : Covered 646 647 := singleton (i := 646) (by rw [show 2*646 = 1292 by decide, phi1292]; decide +kernel)
theorem phi1300 : Nat.totient 1300 = 480 := step (p := 2) (m := 650) (by decide +kernel) (by decide) phi650 (by decide +kernel)
theorem cell651 : Covered 651 652 := singleton (i := 651) (by rw [show 2*651 = 1302 by decide, phi1302]; decide +kernel)
theorem cell652 : Covered 652 653 := singleton (i := 652) (by rw [show 2*652 = 1304 by decide, phi1304]; decide +kernel)
theorem cell654 : Covered 654 655 := singleton (i := 654) (by rw [show 2*654 = 1308 by decide, phi1308]; decide +kernel)
theorem cell657 : Covered 657 658 := singleton (i := 657) (by rw [show 2*657 = 1314 by decide, phi1314]; decide +kernel)
theorem cell658 : Covered 658 659 := singleton (i := 658) (by rw [show 2*658 = 1316 by decide, phi1316]; decide +kernel)
end GoldbachEnergy
