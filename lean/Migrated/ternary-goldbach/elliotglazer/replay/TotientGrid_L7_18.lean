import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_39
import TotientGrid_L4_38
import TotientGrid_L4_39
import TotientGrid_L6_11
import TotientGrid_L6_24
import TotientGrid_L6_25
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1056 : Nat.totient 1056 = 320 := step (p := 2) (m := 528) (by decide +kernel) (by decide) phi528 (by decide +kernel)
theorem grid532x534 : Covered 532 534 := pair cell532 cell533
theorem grid535x537 : Covered 535 537 := pair cell535 cell536
theorem phi1080 : Nat.totient 1080 = 288 := step (p := 2) (m := 540) (by decide +kernel) (by decide) phi540 (by decide +kernel)
theorem phi1088 : Nat.totient 1088 = 512 := step (p := 2) (m := 544) (by decide +kernel) (by decide) phi544 (by decide +kernel)
theorem grid546x548 : Covered 546 548 := pair cell546 cell547
theorem grid550x552 : Covered 550 552 := pair cell550 cell551
theorem cell552 : Covered 552 553 := singleton (i := 552) (by rw [show 2*552 = 1104 by decide, phi1104]; decide +kernel)
end GoldbachEnergy
