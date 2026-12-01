import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_17
import TotientGrid_L2_32
import TotientGrid_L2_33
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1378 : Nat.totient 1378 = 624 := step (p := 2) (m := 689) (by decide +kernel) (by decide) phi689 (by decide +kernel)
theorem cell691 : Covered 691 692 := singleton (i := 691) (by rw [show 2*691 = 1382 by decide, phi1382]; decide +kernel)
theorem phi1388 : Nat.totient 1388 = 692 := step (p := 2) (m := 694) (by decide +kernel) (by decide) phi694 (by decide +kernel)
theorem phi1390 : Nat.totient 1390 = 552 := step (p := 2) (m := 695) (by decide +kernel) (by decide) phi695 (by decide +kernel)
theorem phi1394 : Nat.totient 1394 = 640 := step (p := 2) (m := 697) (by decide +kernel) (by decide) phi697 (by decide +kernel)
theorem phi1396 : Nat.totient 1396 = 696 := step (p := 2) (m := 698) (by decide +kernel) (by decide) phi698 (by decide +kernel)
theorem phi1398 : Nat.totient 1398 = 464 := step (p := 2) (m := 699) (by decide +kernel) (by decide) phi699 (by decide +kernel)
theorem cell701 : Covered 701 702 := singleton (i := 701) (by rw [show 2*701 = 1402 by decide, phi1402]; decide +kernel)
end GoldbachEnergy
