import Totient
import TotientGrid_L0_0
import TotientGrid_L10_4
import TotientGrid_L10_5
import TotientGrid_L10_6
import TotientGrid_L1_0
import TotientGrid_L5_22
import TotientGrid_L5_25
import TotientGrid_L7_12
import TotientGrid_L7_14
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid355x364 : Covered 355 364 := pair grid355x359 grid359x364
theorem grid364x382 : Covered 364 382 := pair grid364x373 grid373x382
theorem grid384x386 : Covered 384 386 := pair cell384 cell385
theorem grid400x409 : Covered 400 409 := pair grid400x404 grid404x409
theorem grid413x418 : Covered 413 418 := pair grid413x415 grid415x418
theorem grid432x437 : Covered 432 437 := pair grid432x434 grid434x437
theorem grid446x450 : Covered 446 450 := pair grid446x448 grid448x450
theorem grid455x473 : Covered 455 473 := pair grid455x464 grid464x473
end GoldbachEnergy
