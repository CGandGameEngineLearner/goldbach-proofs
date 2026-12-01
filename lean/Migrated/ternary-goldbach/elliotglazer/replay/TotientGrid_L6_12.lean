import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_21
import TotientGrid_L4_19
import TotientGrid_L4_20
import TotientGrid_L5_15
import TotientGrid_L5_16
import TotientGrid_L5_17
import TotientGrid_L5_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid273x275 : Covered 273 275 := pair cell273 cell274
theorem cell276 : Covered 276 277 := singleton (i := 276) (by rw [show 2*276 = 552 by decide, phi552]; decide +kernel)
theorem phi560 : Nat.totient 560 = 192 := step (p := 2) (m := 280) (by decide +kernel) (by decide) phi280 (by decide +kernel)
theorem grid282x284 : Covered 282 284 := pair cell282 cell283
theorem grid285x287 : Covered 285 287 := pair cell285 cell286
theorem grid290x292 : Covered 290 292 := pair cell290 cell291
theorem grid292x294 : Covered 292 294 := pair cell292 cell293
theorem cell294 : Covered 294 295 := singleton (i := 294) (by rw [show 2*294 = 588 by decide, phi588]; decide +kernel)
end GoldbachEnergy
