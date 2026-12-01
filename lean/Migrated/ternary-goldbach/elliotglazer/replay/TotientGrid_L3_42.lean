import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_14
import TotientGrid_L2_28
import TotientGrid_L2_29
import TotientGrid_L2_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1166 : Nat.totient 1166 = 520 := step (p := 2) (m := 583) (by decide +kernel) (by decide) phi583 (by decide +kernel)
theorem phi1172 : Nat.totient 1172 = 584 := step (p := 2) (m := 586) (by decide +kernel) (by decide) phi586 (by decide +kernel)
theorem cell587 : Covered 587 588 := singleton (i := 587) (by rw [show 2*587 = 1174 by decide, phi1174]; decide +kernel)
theorem phi1178 : Nat.totient 1178 = 540 := step (p := 2) (m := 589) (by decide +kernel) (by decide) phi589 (by decide +kernel)
theorem phi1182 : Nat.totient 1182 = 392 := step (p := 2) (m := 591) (by decide +kernel) (by decide) phi591 (by decide +kernel)
theorem cell593 : Covered 593 594 := singleton (i := 593) (by rw [show 2*593 = 1186 by decide, phi1186]; decide +kernel)
theorem phi595 : Nat.totient 595 = 384 := step (p := 5) (m := 119) (by decide +kernel) (by decide) phi119 (by decide +kernel)
theorem phi1194 : Nat.totient 1194 = 396 := step (p := 2) (m := 597) (by decide +kernel) (by decide) phi597 (by decide +kernel)
end GoldbachEnergy
