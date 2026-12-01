import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_10
import TotientGrid_L3_18
import TotientGrid_L3_19
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell253 : Covered 253 254 := singleton (i := 253) (by rw [show 2*253 = 506 by decide, phi506]; decide +kernel)
theorem cell254 : Covered 254 255 := singleton (i := 254) (by rw [show 2*254 = 508 by decide, phi508]; decide +kernel)
theorem phi510 : Nat.totient 510 = 128 := step (p := 2) (m := 255) (by decide +kernel) (by decide) phi255 (by decide +kernel)
theorem phi516 : Nat.totient 516 = 168 := step (p := 2) (m := 258) (by decide +kernel) (by decide) phi258 (by decide +kernel)
theorem cell259 : Covered 259 260 := singleton (i := 259) (by rw [show 2*259 = 518 by decide, phi518]; decide +kernel)
theorem phi522 : Nat.totient 522 = 168 := step (p := 2) (m := 261) (by decide +kernel) (by decide) phi261 (by decide +kernel)
theorem cell262 : Covered 262 263 := singleton (i := 262) (by rw [show 2*262 = 524 by decide, phi524]; decide +kernel)
theorem cell265 : Covered 265 266 := singleton (i := 265) (by rw [show 2*265 = 530 by decide, phi530]; decide +kernel)
end GoldbachEnergy
