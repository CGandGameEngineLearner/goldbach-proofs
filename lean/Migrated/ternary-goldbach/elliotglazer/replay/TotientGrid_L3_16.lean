import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_10
import TotientGrid_L2_11
import TotientGrid_L2_5
import TotientGrid_L2_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi418 : Nat.totient 418 = 180 := step (p := 2) (m := 209) (by decide +kernel) (by decide) phi209 (by decide +kernel)
theorem cell211 : Covered 211 212 := singleton (i := 211) (by rw [show 2*211 = 422 by decide, phi422]; decide +kernel)
theorem phi426 : Nat.totient 426 = 140 := step (p := 2) (m := 213) (by decide +kernel) (by decide) phi213 (by decide +kernel)
theorem phi428 : Nat.totient 428 = 212 := step (p := 2) (m := 214) (by decide +kernel) (by decide) phi214 (by decide +kernel)
theorem phi430 : Nat.totient 430 = 168 := step (p := 2) (m := 215) (by decide +kernel) (by decide) phi215 (by decide +kernel)
theorem phi434 : Nat.totient 434 = 180 := step (p := 2) (m := 217) (by decide +kernel) (by decide) phi217 (by decide +kernel)
theorem phi436 : Nat.totient 436 = 216 := step (p := 2) (m := 218) (by decide +kernel) (by decide) phi218 (by decide +kernel)
theorem phi438 : Nat.totient 438 = 144 := step (p := 2) (m := 219) (by decide +kernel) (by decide) phi219 (by decide +kernel)
end GoldbachEnergy
