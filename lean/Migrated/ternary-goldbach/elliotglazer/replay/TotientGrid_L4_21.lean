import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_11
import TotientGrid_L3_22
import TotientGrid_L3_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi584 : Nat.totient 584 = 288 := step (p := 2) (m := 292) (by decide +kernel) (by decide) phi292 (by decide +kernel)
theorem cell295 : Covered 295 296 := singleton (i := 295) (by rw [show 2*295 = 590 by decide, phi590]; decide +kernel)
theorem phi297 : Nat.totient 297 = 180 := step (p := 3) (m := 99) (by decide +kernel) (by decide) phi99 (by decide +kernel)
theorem cell298 : Covered 298 299 := singleton (i := 298) (by rw [show 2*298 = 596 by decide, phi596]; decide +kernel)
theorem cell299 : Covered 299 300 := singleton (i := 299) (by rw [show 2*299 = 598 by decide, phi598]; decide +kernel)
theorem cell301 : Covered 301 302 := singleton (i := 301) (by rw [show 2*301 = 602 by decide, phi602]; decide +kernel)
theorem cell302 : Covered 302 303 := singleton (i := 302) (by rw [show 2*302 = 604 by decide, phi604]; decide +kernel)
theorem cell303 : Covered 303 304 := singleton (i := 303) (by rw [show 2*303 = 606 by decide, phi606]; decide +kernel)
end GoldbachEnergy
