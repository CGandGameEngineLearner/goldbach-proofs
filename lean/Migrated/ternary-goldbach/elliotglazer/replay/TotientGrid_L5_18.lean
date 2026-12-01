import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_11
import TotientGrid_L4_22
import TotientGrid_L4_23
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell316 : Covered 316 317 := singleton (i := 316) (by rw [show 2*316 = 632 by decide, phi632]; decide +kernel)
theorem cell318 : Covered 318 319 := singleton (i := 318) (by rw [show 2*318 = 636 by decide, phi636]; decide +kernel)
theorem cell322 : Covered 322 323 := singleton (i := 322) (by rw [show 2*322 = 644 by decide, phi644]; decide +kernel)
theorem cell325 : Covered 325 326 := singleton (i := 325) (by rw [show 2*325 = 650 by decide, phi650]; decide +kernel)
theorem grid326x328 : Covered 326 328 := pair cell326 cell327
theorem phi656 : Nat.totient 656 = 320 := step (p := 2) (m := 328) (by decide +kernel) (by decide) phi328 (by decide +kernel)
theorem phi660 : Nat.totient 660 = 160 := step (p := 2) (m := 330) (by decide +kernel) (by decide) phi330 (by decide +kernel)
theorem cell332 : Covered 332 333 := singleton (i := 332) (by rw [show 2*332 = 664 by decide, phi664]; decide +kernel)
end GoldbachEnergy
