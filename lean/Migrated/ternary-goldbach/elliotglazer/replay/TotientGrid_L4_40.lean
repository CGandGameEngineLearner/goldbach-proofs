import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_20
import TotientGrid_L3_40
import TotientGrid_L3_41
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell554 : Covered 554 555 := singleton (i := 554) (by rw [show 2*554 = 1108 by decide, phi1108]; decide +kernel)
theorem phi1110 : Nat.totient 1110 = 288 := step (p := 2) (m := 555) (by decide +kernel) (by decide) phi555 (by decide +kernel)
theorem phi1112 : Nat.totient 1112 = 552 := step (p := 2) (m := 556) (by decide +kernel) (by decide) phi556 (by decide +kernel)
theorem cell559 : Covered 559 560 := singleton (i := 559) (by rw [show 2*559 = 1118 by decide, phi1118]; decide +kernel)
theorem phi1122 : Nat.totient 1122 = 320 := step (p := 2) (m := 561) (by decide +kernel) (by decide) phi561 (by decide +kernel)
theorem cell562 : Covered 562 563 := singleton (i := 562) (by rw [show 2*562 = 1124 by decide, phi1124]; decide +kernel)
theorem cell565 : Covered 565 566 := singleton (i := 565) (by rw [show 2*565 = 1130 by decide, phi1130]; decide +kernel)
theorem cell566 : Covered 566 567 := singleton (i := 566) (by rw [show 2*566 = 1132 by decide, phi1132]; decide +kernel)
end GoldbachEnergy
