import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_10
import TotientGrid_L2_29
import TotientGrid_L2_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell599 : Covered 599 600 := singleton (i := 599) (by rw [show 2*599 = 1198 by decide, phi1198]; decide +kernel)
theorem cell601 : Covered 601 602 := singleton (i := 601) (by rw [show 2*601 = 1202 by decide, phi1202]; decide +kernel)
theorem phi603 : Nat.totient 603 = 396 := step (p := 3) (m := 201) (by decide +kernel) (by decide) phi201 (by decide +kernel)
theorem phi605 : Nat.totient 605 = 440 := step (p := 5) (m := 121) (by decide +kernel) (by decide) phi121 (by decide +kernel)
theorem cell607 : Covered 607 608 := singleton (i := 607) (by rw [show 2*607 = 1214 by decide, phi1214]; decide +kernel)
theorem phi609 : Nat.totient 609 = 336 := step (p := 3) (m := 203) (by decide +kernel) (by decide) phi203 (by decide +kernel)
theorem phi1222 : Nat.totient 1222 = 552 := step (p := 2) (m := 611) (by decide +kernel) (by decide) phi611 (by decide +kernel)
theorem cell613 : Covered 613 614 := singleton (i := 613) (by rw [show 2*613 = 1226 by decide, phi1226]; decide +kernel)
end GoldbachEnergy
