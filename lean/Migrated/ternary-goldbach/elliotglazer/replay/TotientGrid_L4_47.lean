import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_24
import TotientGrid_L3_46
import TotientGrid_L3_47
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1308 : Nat.totient 1308 = 432 := step (p := 2) (m := 654) (by decide +kernel) (by decide) phi654 (by decide +kernel)
theorem cell655 : Covered 655 656 := singleton (i := 655) (by rw [show 2*655 = 1310 by decide, phi1310]; decide +kernel)
theorem phi1314 : Nat.totient 1314 = 432 := step (p := 2) (m := 657) (by decide +kernel) (by decide) phi657 (by decide +kernel)
theorem phi1316 : Nat.totient 1316 = 552 := step (p := 2) (m := 658) (by decide +kernel) (by decide) phi658 (by decide +kernel)
theorem cell662 : Covered 662 663 := singleton (i := 662) (by rw [show 2*662 = 1324 by decide, phi1324]; decide +kernel)
theorem phi1326 : Nat.totient 1326 = 384 := step (p := 2) (m := 663) (by decide +kernel) (by decide) phi663 (by decide +kernel)
theorem phi1330 : Nat.totient 1330 = 432 := step (p := 2) (m := 665) (by decide +kernel) (by decide) phi665 (by decide +kernel)
theorem cell667 : Covered 667 668 := singleton (i := 667) (by rw [show 2*667 = 1334 by decide, phi1334]; decide +kernel)
end GoldbachEnergy
