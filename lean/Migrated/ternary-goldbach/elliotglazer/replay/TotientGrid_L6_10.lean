import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_18
import TotientGrid_L4_17
import TotientGrid_L5_13
import TotientGrid_L5_14
import TotientGrid_L5_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid237x239 : Covered 237 239 := pair cell237 cell238
theorem grid241x243 : Covered 241 243 := pair cell241 cell242
theorem phi486 : Nat.totient 486 = 162 := step (p := 2) (m := 243) (by decide +kernel) (by decide) phi243 (by decide +kernel)
theorem grid244x246 : Covered 244 246 := pair cell244 cell245
theorem grid246x248 : Covered 246 248 := pair cell246 cell247
theorem cell248 : Covered 248 249 := singleton (i := 248) (by rw [show 2*248 = 496 by decide, phi496]; decide +kernel)
theorem cell250 : Covered 250 251 := singleton (i := 250) (by rw [show 2*250 = 500 by decide, phi500]; decide +kernel)
theorem phi504 : Nat.totient 504 = 144 := step (p := 2) (m := 252) (by decide +kernel) (by decide) phi252 (by decide +kernel)
end GoldbachEnergy
