import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_17
import TotientGrid_L3_25
import TotientGrid_L3_48
import TotientGrid_L3_49
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1364 : Nat.totient 1364 = 600 := step (p := 2) (m := 682) (by decide +kernel) (by decide) phi682 (by decide +kernel)
theorem cell685 : Covered 685 686 := singleton (i := 685) (by rw [show 2*685 = 1370 by decide, phi1370]; decide +kernel)
theorem cell687 : Covered 687 688 := singleton (i := 687) (by rw [show 2*687 = 1374 by decide, phi1374]; decide +kernel)
theorem cell689 : Covered 689 690 := singleton (i := 689) (by rw [show 2*689 = 1378 by decide, phi1378]; decide +kernel)
theorem phi1384 : Nat.totient 1384 = 688 := step (p := 2) (m := 692) (by decide +kernel) (by decide) phi692 (by decide +kernel)
theorem phi693 : Nat.totient 693 = 360 := step (p := 3) (m := 231) (by decide +kernel) (by decide) phi231 (by decide +kernel)
theorem cell694 : Covered 694 695 := singleton (i := 694) (by rw [show 2*694 = 1388 by decide, phi1388]; decide +kernel)
theorem cell695 : Covered 695 696 := singleton (i := 695) (by rw [show 2*695 = 1390 by decide, phi1390]; decide +kernel)
end GoldbachEnergy
