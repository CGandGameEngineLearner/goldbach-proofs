import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_14
import TotientGrid_L3_22
import TotientGrid_L3_42
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi585 : Nat.totient 585 = 288 := step (p := 3) (m := 195) (by decide +kernel) (by decide) phi195 (by decide +kernel)
theorem cell586 : Covered 586 587 := singleton (i := 586) (by rw [show 2*586 = 1172 by decide, phi1172]; decide +kernel)
theorem cell589 : Covered 589 590 := singleton (i := 589) (by rw [show 2*589 = 1178 by decide, phi1178]; decide +kernel)
theorem phi1180 : Nat.totient 1180 = 464 := step (p := 2) (m := 590) (by decide +kernel) (by decide) phi590 (by decide +kernel)
theorem cell591 : Covered 591 592 := singleton (i := 591) (by rw [show 2*591 = 1182 by decide, phi1182]; decide +kernel)
theorem phi1190 : Nat.totient 1190 = 384 := step (p := 2) (m := 595) (by decide +kernel) (by decide) phi595 (by decide +kernel)
theorem phi1192 : Nat.totient 1192 = 592 := step (p := 2) (m := 596) (by decide +kernel) (by decide) phi596 (by decide +kernel)
theorem cell597 : Covered 597 598 := singleton (i := 597) (by rw [show 2*597 = 1194 by decide, phi1194]; decide +kernel)
end GoldbachEnergy
