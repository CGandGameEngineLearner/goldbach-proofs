import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_10
import TotientGrid_L2_4
import TotientGrid_L2_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell197 : Covered 197 198 := singleton (i := 197) (by rw [show 2*197 = 394 by decide, phi394]; decide +kernel)
theorem cell199 : Covered 199 200 := singleton (i := 199) (by rw [show 2*199 = 398 by decide, phi398]; decide +kernel)
theorem phi402 : Nat.totient 402 = 132 := step (p := 2) (m := 201) (by decide +kernel) (by decide) phi201 (by decide +kernel)
theorem phi404 : Nat.totient 404 = 200 := step (p := 2) (m := 202) (by decide +kernel) (by decide) phi202 (by decide +kernel)
theorem phi406 : Nat.totient 406 = 168 := step (p := 2) (m := 203) (by decide +kernel) (by decide) phi203 (by decide +kernel)
theorem phi410 : Nat.totient 410 = 160 := step (p := 2) (m := 205) (by decide +kernel) (by decide) phi205 (by decide +kernel)
theorem phi412 : Nat.totient 412 = 204 := step (p := 2) (m := 206) (by decide +kernel) (by decide) phi206 (by decide +kernel)
theorem phi207 : Nat.totient 207 = 132 := step (p := 3) (m := 69) (by decide +kernel) (by decide) phi69 (by decide +kernel)
end GoldbachEnergy
