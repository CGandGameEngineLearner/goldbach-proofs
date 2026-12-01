import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_14
import TotientGrid_L2_27
import TotientGrid_L2_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1108 : Nat.totient 1108 = 552 := step (p := 2) (m := 554) (by decide +kernel) (by decide) phi554 (by decide +kernel)
theorem phi555 : Nat.totient 555 = 288 := step (p := 3) (m := 185) (by decide +kernel) (by decide) phi185 (by decide +kernel)
theorem cell557 : Covered 557 558 := singleton (i := 557) (by rw [show 2*557 = 1114 by decide, phi1114]; decide +kernel)
theorem phi1118 : Nat.totient 1118 = 504 := step (p := 2) (m := 559) (by decide +kernel) (by decide) phi559 (by decide +kernel)
theorem phi561 : Nat.totient 561 = 320 := step (p := 3) (m := 187) (by decide +kernel) (by decide) phi187 (by decide +kernel)
theorem phi1124 : Nat.totient 1124 = 560 := step (p := 2) (m := 562) (by decide +kernel) (by decide) phi562 (by decide +kernel)
theorem cell563 : Covered 563 564 := singleton (i := 563) (by rw [show 2*563 = 1126 by decide, phi1126]; decide +kernel)
theorem phi1130 : Nat.totient 1130 = 448 := step (p := 2) (m := 565) (by decide +kernel) (by decide) phi565 (by decide +kernel)
end GoldbachEnergy
