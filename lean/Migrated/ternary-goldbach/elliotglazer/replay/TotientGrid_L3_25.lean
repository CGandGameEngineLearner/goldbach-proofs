import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_17
import TotientGrid_L2_2
import TotientGrid_L2_6
import TotientGrid_L2_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell337 : Covered 337 338 := singleton (i := 337) (by rw [show 2*337 = 674 by decide, phi674]; decide +kernel)
theorem phi678 : Nat.totient 678 = 224 := step (p := 2) (m := 339) (by decide +kernel) (by decide) phi339 (by decide +kernel)
theorem phi682 : Nat.totient 682 = 300 := step (p := 2) (m := 341) (by decide +kernel) (by decide) phi341 (by decide +kernel)
theorem phi343 : Nat.totient 343 = 294 := step (p := 7) (m := 49) (by decide +kernel) (by decide) phi49 (by decide +kernel)
theorem phi345 : Nat.totient 345 = 176 := step (p := 3) (m := 115) (by decide +kernel) (by decide) phi115 (by decide +kernel)
theorem phi692 : Nat.totient 692 = 344 := step (p := 2) (m := 346) (by decide +kernel) (by decide) phi346 (by decide +kernel)
theorem cell347 : Covered 347 348 := singleton (i := 347) (by rw [show 2*347 = 694 by decide, phi694]; decide +kernel)
theorem cell349 : Covered 349 350 := singleton (i := 349) (by rw [show 2*349 = 698 by decide, phi698]; decide +kernel)
end GoldbachEnergy
