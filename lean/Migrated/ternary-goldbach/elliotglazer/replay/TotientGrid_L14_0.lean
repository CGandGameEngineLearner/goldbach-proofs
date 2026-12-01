import Totient
import TotientGrid_L0_0
import TotientGrid_L10_4
import TotientGrid_L11_0
import TotientGrid_L11_2
import TotientGrid_L12_0
import TotientGrid_L12_1
import TotientGrid_L12_2
import TotientGrid_L13_0
import TotientGrid_L13_1
import TotientGrid_L1_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1x73 : Covered 1 73 := pair grid1x37 grid37x73
theorem grid109x146 : Covered 109 146 := pair grid109x127 grid127x146
theorem grid182x219 : Covered 182 219 := pair grid182x200 grid200x219
theorem grid255x273 : Covered 255 273 := pair grid255x264 grid264x273
theorem grid292x328 : Covered 292 328 := pair grid292x310 grid310x328
theorem grid328x364 : Covered 328 364 := pair grid328x346 grid346x364
theorem grid382x400 : Covered 382 400 := pair grid382x391 grid391x400
theorem grid400x437 : Covered 400 437 := pair grid400x418 grid418x437
end GoldbachEnergy
