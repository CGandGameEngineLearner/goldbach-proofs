import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_14
import TotientGrid_L2_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi279 : Nat.totient 279 = 180 := step (p := 3) (m := 93) (by decide +kernel) (by decide) phi93 (by decide +kernel)
theorem cell281 : Covered 281 282 := singleton (i := 281) (by rw [show 2*281 = 562 by decide, phi562]; decide +kernel)
theorem cell283 : Covered 283 284 := singleton (i := 283) (by rw [show 2*283 = 566 by decide, phi566]; decide +kernel)
theorem phi285 : Nat.totient 285 = 144 := step (p := 3) (m := 95) (by decide +kernel) (by decide) phi95 (by decide +kernel)
theorem phi574 : Nat.totient 574 = 240 := step (p := 2) (m := 287) (by decide +kernel) (by decide) phi287 (by decide +kernel)
theorem phi578 : Nat.totient 578 = 272 := step (p := 2) (m := 289) (by decide +kernel) (by decide) phi289 (by decide +kernel)
theorem phi582 : Nat.totient 582 = 192 := step (p := 2) (m := 291) (by decide +kernel) (by decide) phi291 (by decide +kernel)
theorem cell293 : Covered 293 294 := singleton (i := 293) (by rw [show 2*293 = 586 by decide, phi586]; decide +kernel)
end GoldbachEnergy
