import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L5_12
import TotientGrid_L5_25
import TotientGrid_L5_26
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell441 : Covered 441 442 := singleton (i := 441) (by rw [show 2*441 = 882 by decide, phi882]; decide +kernel)
theorem cell444 : Covered 444 445 := singleton (i := 444) (by rw [show 2*444 = 888 by decide, phi888]; decide +kernel)
theorem phi900 : Nat.totient 900 = 240 := step (p := 2) (m := 450) (by decide +kernel) (by decide) phi450 (by decide +kernel)
theorem grid452x455 : Covered 452 455 := pair cell452 grid453x455
theorem phi912 : Nat.totient 912 = 288 := step (p := 2) (m := 456) (by decide +kernel) (by decide) phi456 (by decide +kernel)
theorem cell459 : Covered 459 460 := singleton (i := 459) (by rw [show 2*459 = 918 by decide, phi918]; decide +kernel)
theorem cell460 : Covered 460 461 := singleton (i := 460) (by rw [show 2*460 = 920 by decide, phi920]; decide +kernel)
theorem cell462 : Covered 462 463 := singleton (i := 462) (by rw [show 2*462 = 924 by decide, phi924]; decide +kernel)
end GoldbachEnergy
