import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_21
import TotientGrid_L3_41
import TotientGrid_L3_42
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell573 : Covered 573 574 := singleton (i := 573) (by rw [show 2*573 = 1146 by decide, phi1146]; decide +kernel)
theorem phi1148 : Nat.totient 1148 = 480 := step (p := 2) (m := 574) (by decide +kernel) (by decide) phi574 (by decide +kernel)
theorem phi1150 : Nat.totient 1150 = 440 := step (p := 2) (m := 575) (by decide +kernel) (by decide) phi575 (by decide +kernel)
theorem phi1156 : Nat.totient 1156 = 544 := step (p := 2) (m := 578) (by decide +kernel) (by decide) phi578 (by decide +kernel)
theorem cell579 : Covered 579 580 := singleton (i := 579) (by rw [show 2*579 = 1158 by decide, phi1158]; decide +kernel)
theorem cell581 : Covered 581 582 := singleton (i := 581) (by rw [show 2*581 = 1162 by decide, phi1162]; decide +kernel)
theorem phi1164 : Nat.totient 1164 = 384 := step (p := 2) (m := 582) (by decide +kernel) (by decide) phi582 (by decide +kernel)
theorem cell583 : Covered 583 584 := singleton (i := 583) (by rw [show 2*583 = 1166 by decide, phi1166]; decide +kernel)
end GoldbachEnergy
