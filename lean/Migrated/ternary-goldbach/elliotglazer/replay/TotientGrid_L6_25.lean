import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L5_15
import TotientGrid_L5_31
import TotientGrid_L5_32
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1104 : Nat.totient 1104 = 352 := step (p := 2) (m := 552) (by decide +kernel) (by decide) phi552 (by decide +kernel)
theorem grid555x557 : Covered 555 557 := pair cell555 cell556
theorem cell558 : Covered 558 559 := singleton (i := 558) (by rw [show 2*558 = 1116 by decide, phi1116]; decide +kernel)
theorem grid561x564 : Covered 561 564 := pair cell561 grid562x564
theorem cell564 : Covered 564 565 := singleton (i := 564) (by rw [show 2*564 = 1128 by decide, phi1128]; decide +kernel)
theorem phi1134 : Nat.totient 1134 = 324 := step (p := 2) (m := 567) (by decide +kernel) (by decide) phi567 (by decide +kernel)
theorem cell568 : Covered 568 569 := singleton (i := 568) (by rw [show 2*568 = 1136 by decide, phi1136]; decide +kernel)
theorem cell570 : Covered 570 571 := singleton (i := 570) (by rw [show 2*570 = 1140 by decide, phi1140]; decide +kernel)
end GoldbachEnergy
