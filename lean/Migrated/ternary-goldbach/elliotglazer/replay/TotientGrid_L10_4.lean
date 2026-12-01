import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_24
import TotientGrid_L7_11
import TotientGrid_L7_12
import TotientGrid_L8_8
import TotientGrid_L8_9
import TotientGrid_L9_6
import TotientGrid_L9_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid334x337 : Covered 334 337 := pair cell334 grid335x337
theorem grid337x346 : Covered 337 346 := pair grid337x341 grid341x346
theorem grid350x355 : Covered 350 355 := pair grid350x352 grid352x355
theorem grid359x364 : Covered 359 364 := pair grid359x361 grid361x364
theorem grid364x373 : Covered 364 373 := pair grid364x368 grid368x373
theorem grid373x382 : Covered 373 382 := pair grid373x377 grid377x382
theorem cell384 : Covered 384 385 := singleton (i := 384) (by rw [show 2*384 = 768 by decide, phi768]; decide +kernel)
theorem grid391x400 : Covered 391 400 := pair grid391x395 grid395x400
end GoldbachEnergy
