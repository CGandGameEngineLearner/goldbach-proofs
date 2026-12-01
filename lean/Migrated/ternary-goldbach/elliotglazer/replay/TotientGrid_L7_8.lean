import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_18
import TotientGrid_L4_17
import TotientGrid_L4_18
import TotientGrid_L6_10
import TotientGrid_L6_11
import TotientGrid_L6_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi480 : Nat.totient 480 = 128 := step (p := 2) (m := 240) (by decide +kernel) (by decide) phi240 (by decide +kernel)
theorem cell243 : Covered 243 244 := singleton (i := 243) (by rw [show 2*243 = 486 by decide, phi486]; decide +kernel)
theorem grid248x250 : Covered 248 250 := pair cell248 cell249
theorem grid250x252 : Covered 250 252 := pair cell250 cell251
theorem cell252 : Covered 252 253 := singleton (i := 252) (by rw [show 2*252 = 504 by decide, phi504]; decide +kernel)
theorem grid259x261 : Covered 259 261 := pair cell259 cell260
theorem cell264 : Covered 264 265 := singleton (i := 264) (by rw [show 2*264 = 528 by decide, phi528]; decide +kernel)
theorem cell270 : Covered 270 271 := singleton (i := 270) (by rw [show 2*270 = 540 by decide, phi540]; decide +kernel)
end GoldbachEnergy
