import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_26
import TotientGrid_L4_23
import TotientGrid_L4_24
import TotientGrid_L6_15
import TotientGrid_L7_11
import TotientGrid_L8_4
import TotientGrid_L8_8
import TotientGrid_L8_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid323x325 : Covered 323 325 := pair cell323 cell324
theorem grid335x337 : Covered 335 337 := pair cell335 cell336
theorem grid341x346 : Covered 341 346 := pair grid341x343 grid343x346
theorem grid352x355 : Covered 352 355 := pair cell352 grid353x355
theorem grid359x361 : Covered 359 361 := pair cell359 cell360
theorem grid368x373 : Covered 368 373 := pair grid368x370 grid370x373
theorem grid377x382 : Covered 377 382 := pair grid377x379 grid379x382
theorem phi768 : Nat.totient 768 = 256 := step (p := 2) (m := 384) (by decide +kernel) (by decide) phi384 (by decide +kernel)
end GoldbachEnergy
