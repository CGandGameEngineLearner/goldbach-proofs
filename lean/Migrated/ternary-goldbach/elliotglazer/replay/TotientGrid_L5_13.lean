import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_16
import TotientGrid_L4_17
import TotientGrid_L4_5
import TotientGrid_L4_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell230 : Covered 230 231 := singleton (i := 230) (by rw [show 2*230 = 460 by decide, phi460]; decide +kernel)
theorem cell231 : Covered 231 232 := singleton (i := 231) (by rw [show 2*231 = 462 by decide, phi462]; decide +kernel)
theorem phi464 : Nat.totient 464 = 224 := step (p := 2) (m := 232) (by decide +kernel) (by decide) phi232 (by decide +kernel)
theorem phi468 : Nat.totient 468 = 144 := step (p := 2) (m := 234) (by decide +kernel) (by decide) phi234 (by decide +kernel)
theorem cell236 : Covered 236 237 := singleton (i := 236) (by rw [show 2*236 = 472 by decide, phi472]; decide +kernel)
theorem cell238 : Covered 238 239 := singleton (i := 238) (by rw [show 2*238 = 476 by decide, phi476]; decide +kernel)
theorem cell242 : Covered 242 243 := singleton (i := 242) (by rw [show 2*242 = 484 by decide, phi484]; decide +kernel)
theorem phi243 : Nat.totient 243 = 162 := step (p := 3) (m := 81) (by decide +kernel) (by decide) phi81 (by decide +kernel)
end GoldbachEnergy
