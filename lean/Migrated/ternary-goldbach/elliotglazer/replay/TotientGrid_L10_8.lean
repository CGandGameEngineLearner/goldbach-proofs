import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_43
import TotientGrid_L4_46
import TotientGrid_L4_48
import TotientGrid_L7_21
import TotientGrid_L9_11
import TotientGrid_L9_12
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid607x610 : Covered 607 610 := pair cell607 grid608x610
theorem grid610x619 : Covered 610 619 := pair grid610x614 grid614x619
theorem grid623x628 : Covered 623 628 := pair grid623x625 grid625x628
theorem grid628x637 : Covered 628 637 := pair grid628x632 grid632x637
theorem cell640 : Covered 640 641 := singleton (i := 640) (by rw [show 2*640 = 1280 by decide, phi1280]; decide +kernel)
theorem grid648x650 : Covered 648 650 := pair cell648 cell649
theorem grid655x664 : Covered 655 664 := pair grid655x659 grid659x664
theorem grid671x673 : Covered 671 673 := pair cell671 cell672
end GoldbachEnergy
