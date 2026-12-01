import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_2
import TotientGrid_L4_3
import TotientGrid_L5_0
import TotientGrid_L5_1
import TotientGrid_L6_1
import TotientGrid_L7_0
import TotientGrid_L7_1
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid5x10 : Covered 5 10 := pair grid5x7 grid7x10
theorem grid14x19 : Covered 14 19 := pair grid14x16 grid16x19
theorem grid23x28 : Covered 23 28 := pair grid23x25 grid25x28
theorem grid32x34 : Covered 32 34 := pair cell32 cell33
theorem grid34x37 : Covered 34 37 := pair cell34 grid35x37
theorem grid37x41 : Covered 37 41 := pair grid37x39 grid39x41
theorem grid41x46 : Covered 41 46 := pair grid41x43 grid43x46
theorem grid48x50 : Covered 48 50 := pair cell48 cell49
end GoldbachEnergy
