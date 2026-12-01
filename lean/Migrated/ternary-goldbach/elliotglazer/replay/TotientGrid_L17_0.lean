import Totient
import TotientGrid_L0_0
import TotientGrid_L12_6
import TotientGrid_L14_2
import TotientGrid_L14_3
import TotientGrid_L15_0
import TotientGrid_L16_0
import TotientGrid_L16_1
import TotientGrid_L1_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid146x292 : Covered 146 292 := pair grid146x219 grid219x292
theorem grid292x437 : Covered 292 437 := pair grid292x364 grid364x437
theorem grid510x583 : Covered 510 583 := pair grid510x546 grid546x583
theorem grid583x728 : Covered 583 728 := pair grid583x655 grid655x728
theorem grid728x801 : Covered 728 801 := pair grid728x764 grid764x801
theorem grid874x1020 : Covered 874 1020 := pair grid874x947 grid947x1020
theorem grid1020x1056 : Covered 1020 1056 := pair grid1020x1038 grid1038x1056
theorem grid1093x1166 : Covered 1093 1166 := pair grid1093x1129 grid1129x1166
end GoldbachEnergy
