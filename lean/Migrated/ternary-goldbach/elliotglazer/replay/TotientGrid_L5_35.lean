import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_22
import TotientGrid_L4_43
import TotientGrid_L4_44
import TotientGrid_L4_45
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell609 : Covered 609 610 := singleton (i := 609) (by rw [show 2*609 = 1218 by decide, phi1218]; decide +kernel)
theorem cell610 : Covered 610 611 := singleton (i := 610) (by rw [show 2*610 = 1220 by decide, phi1220]; decide +kernel)
theorem cell615 : Covered 615 616 := singleton (i := 615) (by rw [show 2*615 = 1230 by decide, phi1230]; decide +kernel)
theorem cell618 : Covered 618 619 := singleton (i := 618) (by rw [show 2*618 = 1236 by decide, phi1236]; decide +kernel)
theorem phi1240 : Nat.totient 1240 = 480 := step (p := 2) (m := 620) (by decide +kernel) (by decide) phi620 (by decide +kernel)
theorem phi1242 : Nat.totient 1242 = 396 := step (p := 2) (m := 621) (by decide +kernel) (by decide) phi621 (by decide +kernel)
theorem phi1250 : Nat.totient 1250 = 500 := step (p := 2) (m := 625) (by decide +kernel) (by decide) phi625 (by decide +kernel)
theorem cell627 : Covered 627 628 := singleton (i := 627) (by rw [show 2*627 = 1254 by decide, phi1254]; decide +kernel)
end GoldbachEnergy
