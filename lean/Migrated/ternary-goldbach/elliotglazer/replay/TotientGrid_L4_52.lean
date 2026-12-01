import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_18
import TotientGrid_L3_26
import TotientGrid_L3_27
import TotientGrid_L3_51
import TotientGrid_L3_52
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell723 : Covered 723 724 := singleton (i := 723) (by rw [show 2*723 = 1446 by decide, phi1446]; decide +kernel)
theorem phi1448 : Nat.totient 1448 = 720 := step (p := 2) (m := 724) (by decide +kernel) (by decide) phi724 (by decide +kernel)
theorem phi1450 : Nat.totient 1450 = 560 := step (p := 2) (m := 725) (by decide +kernel) (by decide) phi725 (by decide +kernel)
theorem phi1460 : Nat.totient 1460 = 576 := step (p := 2) (m := 730) (by decide +kernel) (by decide) phi730 (by decide +kernel)
theorem cell731 : Covered 731 732 := singleton (i := 731) (by rw [show 2*731 = 1462 by decide, phi1462]; decide +kernel)
theorem cell734 : Covered 734 735 := singleton (i := 734) (by rw [show 2*734 = 1468 by decide, phi1468]; decide +kernel)
theorem phi735 : Nat.totient 735 = 336 := step (p := 3) (m := 245) (by decide +kernel) (by decide) phi245 (by decide +kernel)
theorem cell737 : Covered 737 738 := singleton (i := 737) (by rw [show 2*737 = 1474 by decide, phi1474]; decide +kernel)
end GoldbachEnergy
