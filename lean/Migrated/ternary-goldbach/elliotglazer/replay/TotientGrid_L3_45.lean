import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_11
import TotientGrid_L2_16
import TotientGrid_L2_30
import TotientGrid_L2_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1258 : Nat.totient 1258 = 576 := step (p := 2) (m := 629) (by decide +kernel) (by decide) phi629 (by decide +kernel)
theorem cell631 : Covered 631 632 := singleton (i := 631) (by rw [show 2*631 = 1262 by decide, phi1262]; decide +kernel)
theorem phi1266 : Nat.totient 1266 = 420 := step (p := 2) (m := 633) (by decide +kernel) (by decide) phi633 (by decide +kernel)
theorem phi1268 : Nat.totient 1268 = 632 := step (p := 2) (m := 634) (by decide +kernel) (by decide) phi634 (by decide +kernel)
theorem phi1270 : Nat.totient 1270 = 504 := step (p := 2) (m := 635) (by decide +kernel) (by decide) phi635 (by decide +kernel)
theorem phi637 : Nat.totient 637 = 504 := step (p := 7) (m := 91) (by decide +kernel) (by decide) phi91 (by decide +kernel)
theorem phi639 : Nat.totient 639 = 420 := step (p := 3) (m := 213) (by decide +kernel) (by decide) phi213 (by decide +kernel)
theorem cell641 : Covered 641 642 := singleton (i := 641) (by rw [show 2*641 = 1282 by decide, phi1282]; decide +kernel)
end GoldbachEnergy
