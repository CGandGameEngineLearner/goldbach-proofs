import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_27
import TotientGrid_L4_27
import TotientGrid_L4_28
import TotientGrid_L5_21
import TotientGrid_L5_22
import TotientGrid_L6_16
import TotientGrid_L7_12
import TotientGrid_L7_13
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid364x368 : Covered 364 368 := pair grid364x366 grid366x368
theorem grid368x370 : Covered 368 370 := pair cell368 cell369
theorem grid370x373 : Covered 370 373 := pair cell370 grid371x373
theorem grid373x377 : Covered 373 377 := pair grid373x375 grid375x377
theorem grid377x379 : Covered 377 379 := pair cell377 cell378
theorem grid379x382 : Covered 379 382 := pair cell379 grid380x382
theorem grid388x391 : Covered 388 391 := pair cell388 grid389x391
theorem grid391x393 : Covered 391 393 := pair cell391 cell392
end GoldbachEnergy
