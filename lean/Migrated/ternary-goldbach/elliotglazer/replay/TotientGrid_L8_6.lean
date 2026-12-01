import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_20
import TotientGrid_L3_21
import TotientGrid_L4_18
import TotientGrid_L5_14
import TotientGrid_L6_10
import TotientGrid_L6_11
import TotientGrid_L6_12
import TotientGrid_L7_8
import TotientGrid_L7_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid246x250 : Covered 246 250 := pair grid246x248 grid248x250
theorem grid252x255 : Covered 252 255 := pair cell252 grid253x255
theorem grid259x264 : Covered 259 264 := pair grid259x261 grid261x264
theorem grid264x266 : Covered 264 266 := pair cell264 cell265
theorem grid271x273 : Covered 271 273 := pair cell271 cell272
theorem grid273x277 : Covered 273 277 := pair grid273x275 grid275x277
theorem grid280x282 : Covered 280 282 := pair cell280 cell281
theorem grid282x287 : Covered 282 287 := pair grid282x284 grid284x287
end GoldbachEnergy
