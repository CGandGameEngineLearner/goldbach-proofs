import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_14
import TotientGrid_L2_27
import TotientGrid_L2_28
import TotientGrid_L2_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1132 : Nat.totient 1132 = 564 := step (p := 2) (m := 566) (by decide +kernel) (by decide) phi566 (by decide +kernel)
theorem cell569 : Covered 569 570 := singleton (i := 569) (by rw [show 2*569 = 1138 by decide, phi1138]; decide +kernel)
theorem cell571 : Covered 571 572 := singleton (i := 571) (by rw [show 2*571 = 1142 by decide, phi1142]; decide +kernel)
theorem phi1146 : Nat.totient 1146 = 380 := step (p := 2) (m := 573) (by decide +kernel) (by decide) phi573 (by decide +kernel)
theorem phi575 : Nat.totient 575 = 440 := step (p := 5) (m := 115) (by decide +kernel) (by decide) phi115 (by decide +kernel)
theorem cell577 : Covered 577 578 := singleton (i := 577) (by rw [show 2*577 = 1154 by decide, phi1154]; decide +kernel)
theorem phi1158 : Nat.totient 1158 = 384 := step (p := 2) (m := 579) (by decide +kernel) (by decide) phi579 (by decide +kernel)
theorem phi1162 : Nat.totient 1162 = 492 := step (p := 2) (m := 581) (by decide +kernel) (by decide) phi581 (by decide +kernel)
end GoldbachEnergy
