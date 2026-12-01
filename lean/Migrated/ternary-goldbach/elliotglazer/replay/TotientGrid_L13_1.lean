import Totient
import TotientGrid_L0_0
import TotientGrid_L10_3
import TotientGrid_L10_4
import TotientGrid_L10_5
import TotientGrid_L10_6
import TotientGrid_L11_3
import TotientGrid_L12_1
import TotientGrid_L12_2
import TotientGrid_L1_0
import TotientGrid_L8_12
import TotientGrid_L9_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid310x328 : Covered 310 328 := pair grid310x319 grid319x328
theorem grid328x346 : Covered 328 346 := pair grid328x337 grid337x346
theorem grid382x391 : Covered 382 391 := pair grid382x386 grid386x391
theorem grid400x418 : Covered 400 418 := pair grid400x409 grid409x418
theorem grid418x437 : Covered 418 437 := pair grid418x427 grid427x437
theorem grid437x455 : Covered 437 455 := pair grid437x446 grid446x455
theorem grid473x482 : Covered 473 482 := pair grid473x477 grid477x482
theorem grid491x510 : Covered 491 510 := pair grid491x500 grid500x510
end GoldbachEnergy
