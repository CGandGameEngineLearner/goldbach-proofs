import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_20
import TotientGrid_L4_21
import TotientGrid_L4_41
import TotientGrid_L4_42
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell574 : Covered 574 575 := singleton (i := 574) (by rw [show 2*574 = 1148 by decide, phi1148]; decide +kernel)
theorem cell575 : Covered 575 576 := singleton (i := 575) (by rw [show 2*575 = 1150 by decide, phi1150]; decide +kernel)
theorem cell578 : Covered 578 579 := singleton (i := 578) (by rw [show 2*578 = 1156 by decide, phi1156]; decide +kernel)
theorem phi1160 : Nat.totient 1160 = 448 := step (p := 2) (m := 580) (by decide +kernel) (by decide) phi580 (by decide +kernel)
theorem cell582 : Covered 582 583 := singleton (i := 582) (by rw [show 2*582 = 1164 by decide, phi1164]; decide +kernel)
theorem phi1168 : Nat.totient 1168 = 576 := step (p := 2) (m := 584) (by decide +kernel) (by decide) phi584 (by decide +kernel)
theorem phi1170 : Nat.totient 1170 = 288 := step (p := 2) (m := 585) (by decide +kernel) (by decide) phi585 (by decide +kernel)
theorem cell590 : Covered 590 591 := singleton (i := 590) (by rw [show 2*590 = 1180 by decide, phi1180]; decide +kernel)
end GoldbachEnergy
