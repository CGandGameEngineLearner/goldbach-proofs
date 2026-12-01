import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_17
import TotientGrid_L3_6
import TotientGrid_L3_8
import TotientGrid_L3_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell221 : Covered 221 222 := singleton (i := 221) (by rw [show 2*221 = 442 by decide, phi442]; decide +kernel)
theorem phi444 : Nat.totient 444 = 144 := step (p := 2) (m := 222) (by decide +kernel) (by decide) phi222 (by decide +kernel)
theorem phi225 : Nat.totient 225 = 120 := step (p := 3) (m := 75) (by decide +kernel) (by decide) phi75 (by decide +kernel)
theorem cell226 : Covered 226 227 := singleton (i := 226) (by rw [show 2*226 = 452 by decide, phi452]; decide +kernel)
theorem phi460 : Nat.totient 460 = 176 := step (p := 2) (m := 230) (by decide +kernel) (by decide) phi230 (by decide +kernel)
theorem phi462 : Nat.totient 462 = 120 := step (p := 2) (m := 231) (by decide +kernel) (by decide) phi231 (by decide +kernel)
theorem cell235 : Covered 235 236 := singleton (i := 235) (by rw [show 2*235 = 470 by decide, phi470]; decide +kernel)
theorem phi472 : Nat.totient 472 = 232 := step (p := 2) (m := 236) (by decide +kernel) (by decide) phi236 (by decide +kernel)
end GoldbachEnergy
