import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_20
import TotientGrid_L4_22
import TotientGrid_L5_16
import TotientGrid_L6_11
import TotientGrid_L6_14
import TotientGrid_L7_9
import TotientGrid_L8_7
import TotientGrid_L9_5
import TotientGrid_L9_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid268x273 : Covered 268 273 := pair grid268x270 grid270x273
theorem grid277x282 : Covered 277 282 := pair grid277x279 grid279x282
theorem grid287x289 : Covered 287 289 := pair cell287 cell288
theorem grid296x301 : Covered 296 301 := pair grid296x298 grid298x301
theorem grid301x310 : Covered 301 310 := pair grid301x305 grid305x310
theorem grid310x319 : Covered 310 319 := pair grid310x314 grid314x319
theorem grid319x321 : Covered 319 321 := pair cell319 cell320
theorem grid323x328 : Covered 323 328 := pair grid323x325 grid325x328
end GoldbachEnergy
