import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_12
import TotientGrid_L3_18
import TotientGrid_L3_35
import TotientGrid_L3_36
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell485 : Covered 485 486 := singleton (i := 485) (by rw [show 2*485 = 970 by decide, phi970]; decide +kernel)
theorem cell489 : Covered 489 490 := singleton (i := 489) (by rw [show 2*489 = 978 by decide, phi978]; decide +kernel)
theorem cell493 : Covered 493 494 := singleton (i := 493) (by rw [show 2*493 = 986 by decide, phi986]; decide +kernel)
theorem phi988 : Nat.totient 988 = 432 := step (p := 2) (m := 494) (by decide +kernel) (by decide) phi494 (by decide +kernel)
theorem phi495 : Nat.totient 495 = 240 := step (p := 3) (m := 165) (by decide +kernel) (by decide) phi165 (by decide +kernel)
theorem cell497 : Covered 497 498 := singleton (i := 497) (by rw [show 2*497 = 994 by decide, phi994]; decide +kernel)
theorem phi996 : Nat.totient 996 = 328 := step (p := 2) (m := 498) (by decide +kernel) (by decide) phi498 (by decide +kernel)
theorem cell501 : Covered 501 502 := singleton (i := 501) (by rw [show 2*501 = 1002 by decide, phi1002]; decide +kernel)
end GoldbachEnergy
