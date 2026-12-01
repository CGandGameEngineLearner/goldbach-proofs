import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_15
import TotientGrid_L3_28
import TotientGrid_L3_29
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell391 : Covered 391 392 := singleton (i := 391) (by rw [show 2*391 = 782 by decide, phi782]; decide +kernel)
theorem cell393 : Covered 393 394 := singleton (i := 393) (by rw [show 2*393 = 786 by decide, phi786]; decide +kernel)
theorem cell394 : Covered 394 395 := singleton (i := 394) (by rw [show 2*394 = 788 by decide, phi788]; decide +kernel)
theorem cell395 : Covered 395 396 := singleton (i := 395) (by rw [show 2*395 = 790 by decide, phi790]; decide +kernel)
theorem cell398 : Covered 398 399 := singleton (i := 398) (by rw [show 2*398 = 796 by decide, phi796]; decide +kernel)
theorem phi798 : Nat.totient 798 = 216 := step (p := 2) (m := 399) (by decide +kernel) (by decide) phi399 (by decide +kernel)
theorem phi804 : Nat.totient 804 = 264 := step (p := 2) (m := 402) (by decide +kernel) (by decide) phi402 (by decide +kernel)
theorem cell403 : Covered 403 404 := singleton (i := 403) (by rw [show 2*403 = 806 by decide, phi806]; decide +kernel)
end GoldbachEnergy
