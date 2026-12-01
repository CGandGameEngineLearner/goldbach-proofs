import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L5_2
import TotientGrid_L6_0
import TotientGrid_L6_2
import TotientGrid_L7_0
import TotientGrid_L8_0
import TotientGrid_L8_1
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1x10 : Covered 1 10 := pair grid1x5 grid5x10
theorem grid10x19 : Covered 10 19 := pair grid10x14 grid14x19
theorem grid19x28 : Covered 19 28 := pair grid19x23 grid23x28
theorem grid32x37 : Covered 32 37 := pair grid32x34 grid34x37
theorem grid37x46 : Covered 37 46 := pair grid37x41 grid41x46
theorem grid46x50 : Covered 46 50 := pair grid46x48 grid48x50
theorem grid50x55 : Covered 50 55 := pair grid50x52 grid52x55
theorem grid55x64 : Covered 55 64 := pair grid55x59 grid59x64
end GoldbachEnergy
