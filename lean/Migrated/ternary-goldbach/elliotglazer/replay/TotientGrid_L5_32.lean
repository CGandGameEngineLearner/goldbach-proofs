import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_40
import TotientGrid_L4_13
import TotientGrid_L4_19
import TotientGrid_L4_20
import TotientGrid_L4_40
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1116 : Nat.totient 1116 = 360 := step (p := 2) (m := 558) (by decide +kernel) (by decide) phi558 (by decide +kernel)
theorem cell561 : Covered 561 562 := singleton (i := 561) (by rw [show 2*561 = 1122 by decide, phi1122]; decide +kernel)
theorem grid562x564 : Covered 562 564 := pair cell562 cell563
theorem phi1128 : Nat.totient 1128 = 368 := step (p := 2) (m := 564) (by decide +kernel) (by decide) phi564 (by decide +kernel)
theorem phi567 : Nat.totient 567 = 324 := step (p := 3) (m := 189) (by decide +kernel) (by decide) phi189 (by decide +kernel)
theorem phi1136 : Nat.totient 1136 = 560 := step (p := 2) (m := 568) (by decide +kernel) (by decide) phi568 (by decide +kernel)
theorem phi1140 : Nat.totient 1140 = 288 := step (p := 2) (m := 570) (by decide +kernel) (by decide) phi570 (by decide +kernel)
theorem phi1144 : Nat.totient 1144 = 480 := step (p := 2) (m := 572) (by decide +kernel) (by decide) phi572 (by decide +kernel)
end GoldbachEnergy
