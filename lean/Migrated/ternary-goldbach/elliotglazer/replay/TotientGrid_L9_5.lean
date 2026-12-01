import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_21
import TotientGrid_L5_16
import TotientGrid_L5_17
import TotientGrid_L6_13
import TotientGrid_L7_10
import TotientGrid_L7_8
import TotientGrid_L8_6
import TotientGrid_L8_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid270x273 : Covered 270 273 := pair cell270 grid271x273
theorem grid279x282 : Covered 279 282 := pair cell279 grid280x282
theorem cell288 : Covered 288 289 := singleton (i := 288) (by rw [show 2*288 = 576 by decide, phi576]; decide +kernel)
theorem grid298x301 : Covered 298 301 := pair cell298 grid299x301
theorem grid301x305 : Covered 301 305 := pair grid301x303 grid303x305
theorem grid305x310 : Covered 305 310 := pair grid305x307 grid307x310
theorem grid310x314 : Covered 310 314 := pair grid310x312 grid312x314
theorem cell320 : Covered 320 321 := singleton (i := 320) (by rw [show 2*320 = 640 by decide, phi640]; decide +kernel)
end GoldbachEnergy
