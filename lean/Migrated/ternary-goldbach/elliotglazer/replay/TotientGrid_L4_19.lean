import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_10
import TotientGrid_L3_20
import TotientGrid_L3_21
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi532 : Nat.totient 532 = 216 := step (p := 2) (m := 266) (by decide +kernel) (by decide) phi266 (by decide +kernel)
theorem cell267 : Covered 267 268 := singleton (i := 267) (by rw [show 2*267 = 534 by decide, phi534]; decide +kernel)
theorem phi536 : Nat.totient 536 = 264 := step (p := 2) (m := 268) (by decide +kernel) (by decide) phi268 (by decide +kernel)
theorem phi546 : Nat.totient 546 = 144 := step (p := 2) (m := 273) (by decide +kernel) (by decide) phi273 (by decide +kernel)
theorem cell274 : Covered 274 275 := singleton (i := 274) (by rw [show 2*274 = 548 by decide, phi548]; decide +kernel)
theorem phi550 : Nat.totient 550 = 200 := step (p := 2) (m := 275) (by decide +kernel) (by decide) phi275 (by decide +kernel)
theorem cell278 : Covered 278 279 := singleton (i := 278) (by rw [show 2*278 = 556 by decide, phi556]; decide +kernel)
theorem phi558 : Nat.totient 558 = 180 := step (p := 2) (m := 279) (by decide +kernel) (by decide) phi279 (by decide +kernel)
end GoldbachEnergy
