import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_23
import TotientGrid_L3_44
import TotientGrid_L3_45
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell626 : Covered 626 627 := singleton (i := 626) (by rw [show 2*626 = 1252 by decide, phi1252]; decide +kernel)
theorem phi1254 : Nat.totient 1254 = 360 := step (p := 2) (m := 627) (by decide +kernel) (by decide) phi627 (by decide +kernel)
theorem phi1256 : Nat.totient 1256 = 624 := step (p := 2) (m := 628) (by decide +kernel) (by decide) phi628 (by decide +kernel)
theorem cell629 : Covered 629 630 := singleton (i := 629) (by rw [show 2*629 = 1258 by decide, phi1258]; decide +kernel)
theorem cell633 : Covered 633 634 := singleton (i := 633) (by rw [show 2*633 = 1266 by decide, phi1266]; decide +kernel)
theorem cell634 : Covered 634 635 := singleton (i := 634) (by rw [show 2*634 = 1268 by decide, phi1268]; decide +kernel)
theorem cell635 : Covered 635 636 := singleton (i := 635) (by rw [show 2*635 = 1270 by decide, phi1270]; decide +kernel)
theorem phi1274 : Nat.totient 1274 = 504 := step (p := 2) (m := 637) (by decide +kernel) (by decide) phi637 (by decide +kernel)
end GoldbachEnergy
