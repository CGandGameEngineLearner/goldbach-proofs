import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_12
import TotientGrid_L3_23
import TotientGrid_L3_24
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell321 : Covered 321 322 := singleton (i := 321) (by rw [show 2*321 = 642 by decide, phi642]; decide +kernel)
theorem phi644 : Nat.totient 644 = 264 := step (p := 2) (m := 322) (by decide +kernel) (by decide) phi322 (by decide +kernel)
theorem cell323 : Covered 323 324 := singleton (i := 323) (by rw [show 2*323 = 646 by decide, phi646]; decide +kernel)
theorem phi650 : Nat.totient 650 = 240 := step (p := 2) (m := 325) (by decide +kernel) (by decide) phi325 (by decide +kernel)
theorem cell326 : Covered 326 327 := singleton (i := 326) (by rw [show 2*326 = 652 by decide, phi652]; decide +kernel)
theorem cell327 : Covered 327 328 := singleton (i := 327) (by rw [show 2*327 = 654 by decide, phi654]; decide +kernel)
theorem cell329 : Covered 329 330 := singleton (i := 329) (by rw [show 2*329 = 658 by decide, phi658]; decide +kernel)
theorem phi664 : Nat.totient 664 = 328 := step (p := 2) (m := 332) (by decide +kernel) (by decide) phi332 (by decide +kernel)
end GoldbachEnergy
