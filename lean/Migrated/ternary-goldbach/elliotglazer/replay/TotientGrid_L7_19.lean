import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_40
import TotientGrid_L3_41
import TotientGrid_L4_40
import TotientGrid_L4_41
import TotientGrid_L6_12
import TotientGrid_L6_25
import TotientGrid_L6_26
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid557x559 : Covered 557 559 := pair cell557 cell558
theorem phi1120 : Nat.totient 1120 = 384 := step (p := 2) (m := 560) (by decide +kernel) (by decide) phi560 (by decide +kernel)
theorem grid564x566 : Covered 564 566 := pair cell564 cell565
theorem cell567 : Covered 567 568 := singleton (i := 567) (by rw [show 2*567 = 1134 by decide, phi1134]; decide +kernel)
theorem grid568x570 : Covered 568 570 := pair cell568 cell569
theorem grid571x573 : Covered 571 573 := pair cell571 cell572
theorem grid580x583 : Covered 580 583 := pair cell580 grid581x583
theorem grid583x585 : Covered 583 585 := pair cell583 cell584
end GoldbachEnergy
