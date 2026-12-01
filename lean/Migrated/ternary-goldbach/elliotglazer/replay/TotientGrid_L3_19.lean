import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_13
import TotientGrid_L2_4
import TotientGrid_L2_6
import TotientGrid_L2_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi508 : Nat.totient 508 = 252 := step (p := 2) (m := 254) (by decide +kernel) (by decide) phi254 (by decide +kernel)
theorem phi255 : Nat.totient 255 = 128 := step (p := 3) (m := 85) (by decide +kernel) (by decide) phi85 (by decide +kernel)
theorem cell257 : Covered 257 258 := singleton (i := 257) (by rw [show 2*257 = 514 by decide, phi514]; decide +kernel)
theorem phi518 : Nat.totient 518 = 216 := step (p := 2) (m := 259) (by decide +kernel) (by decide) phi259 (by decide +kernel)
theorem phi261 : Nat.totient 261 = 168 := step (p := 3) (m := 87) (by decide +kernel) (by decide) phi87 (by decide +kernel)
theorem phi524 : Nat.totient 524 = 260 := step (p := 2) (m := 262) (by decide +kernel) (by decide) phi262 (by decide +kernel)
theorem cell263 : Covered 263 264 := singleton (i := 263) (by rw [show 2*263 = 526 by decide, phi526]; decide +kernel)
theorem phi530 : Nat.totient 530 = 208 := step (p := 2) (m := 265) (by decide +kernel) (by decide) phi265 (by decide +kernel)
end GoldbachEnergy
