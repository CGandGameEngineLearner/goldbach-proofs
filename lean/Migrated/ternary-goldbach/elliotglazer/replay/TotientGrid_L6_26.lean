import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_41
import TotientGrid_L5_17
import TotientGrid_L5_32
import TotientGrid_L5_33
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell572 : Covered 572 573 := singleton (i := 572) (by rw [show 2*572 = 1144 by decide, phi1144]; decide +kernel)
theorem grid573x575 : Covered 573 575 := pair cell573 cell574
theorem grid578x580 : Covered 578 580 := pair cell578 cell579
theorem cell580 : Covered 580 581 := singleton (i := 580) (by rw [show 2*580 = 1160 by decide, phi1160]; decide +kernel)
theorem grid581x583 : Covered 581 583 := pair cell581 cell582
theorem cell584 : Covered 584 585 := singleton (i := 584) (by rw [show 2*584 = 1168 by decide, phi1168]; decide +kernel)
theorem cell585 : Covered 585 586 := singleton (i := 585) (by rw [show 2*585 = 1170 by decide, phi1170]; decide +kernel)
theorem phi1176 : Nat.totient 1176 = 336 := step (p := 2) (m := 588) (by decide +kernel) (by decide) phi588 (by decide +kernel)
end GoldbachEnergy
