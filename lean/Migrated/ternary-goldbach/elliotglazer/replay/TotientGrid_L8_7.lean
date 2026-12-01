import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_22
import TotientGrid_L3_23
import TotientGrid_L4_21
import TotientGrid_L6_12
import TotientGrid_L7_10
import TotientGrid_L7_4
import TotientGrid_L7_5
import TotientGrid_L7_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi576 : Nat.totient 576 = 192 := step (p := 2) (m := 288) (by decide +kernel) (by decide) phi288 (by decide +kernel)
theorem grid292x296 : Covered 292 296 := pair grid292x294 grid294x296
theorem grid299x301 : Covered 299 301 := pair cell299 cell300
theorem grid303x305 : Covered 303 305 := pair cell303 cell304
theorem grid307x310 : Covered 307 310 := pair cell307 grid308x310
theorem grid312x314 : Covered 312 314 := pair cell312 cell313
theorem grid314x319 : Covered 314 319 := pair grid314x316 grid316x319
theorem phi640 : Nat.totient 640 = 256 := step (p := 2) (m := 320) (by decide +kernel) (by decide) phi320 (by decide +kernel)
end GoldbachEnergy
