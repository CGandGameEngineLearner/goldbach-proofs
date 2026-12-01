import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L5_26
import TotientGrid_L6_19
import TotientGrid_L6_20
import TotientGrid_L7_15
import TotientGrid_L8_11
import TotientGrid_L8_12
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid437x441 : Covered 437 441 := pair grid437x439 grid439x441
theorem grid441x446 : Covered 441 446 := pair grid441x443 grid443x446
theorem cell448 : Covered 448 449 := singleton (i := 448) (by rw [show 2*448 = 896 by decide, phi896]; decide +kernel)
theorem grid450x455 : Covered 450 455 := pair grid450x452 grid452x455
theorem grid455x459 : Covered 455 459 := pair grid455x457 grid457x459
theorem grid459x464 : Covered 459 464 := pair grid459x461 grid461x464
theorem grid464x468 : Covered 464 468 := pair grid464x466 grid466x468
theorem grid468x473 : Covered 468 473 := pair grid468x470 grid470x473
end GoldbachEnergy
