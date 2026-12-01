import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_21
import TotientGrid_L2_4
import TotientGrid_L2_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi423 : Nat.totient 423 = 276 := step (p := 3) (m := 141) (by decide +kernel) (by decide) phi141 (by decide +kernel)
theorem phi425 : Nat.totient 425 = 320 := step (p := 5) (m := 85) (by decide +kernel) (by decide) phi85 (by decide +kernel)
theorem phi854 : Nat.totient 854 = 360 := step (p := 2) (m := 427) (by decide +kernel) (by decide) phi427 (by decide +kernel)
theorem phi429 : Nat.totient 429 = 240 := step (p := 3) (m := 143) (by decide +kernel) (by decide) phi143 (by decide +kernel)
theorem cell431 : Covered 431 432 := singleton (i := 431) (by rw [show 2*431 = 862 by decide, phi862]; decide +kernel)
theorem cell433 : Covered 433 434 := singleton (i := 433) (by rw [show 2*433 = 866 by decide, phi866]; decide +kernel)
theorem phi435 : Nat.totient 435 = 224 := step (p := 3) (m := 145) (by decide +kernel) (by decide) phi145 (by decide +kernel)
theorem phi874 : Nat.totient 874 = 396 := step (p := 2) (m := 437) (by decide +kernel) (by decide) phi437 (by decide +kernel)
end GoldbachEnergy
