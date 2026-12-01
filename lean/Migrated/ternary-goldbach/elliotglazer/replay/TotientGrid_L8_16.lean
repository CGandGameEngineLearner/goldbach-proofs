import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_43
import TotientGrid_L3_45
import TotientGrid_L3_46
import TotientGrid_L4_45
import TotientGrid_L6_28
import TotientGrid_L7_10
import TotientGrid_L7_21
import TotientGrid_L7_22
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid612x614 : Covered 612 614 := pair cell612 cell613
theorem grid616x619 : Covered 616 619 := pair cell616 grid617x619
theorem grid619x623 : Covered 619 623 := pair grid619x621 grid621x623
theorem cell624 : Covered 624 625 := singleton (i := 624) (by rw [show 2*624 = 1248 by decide, phi1248]; decide +kernel)
theorem grid630x632 : Covered 630 632 := pair cell630 cell631
theorem grid634x637 : Covered 634 637 := pair cell634 grid635x637
theorem grid643x646 : Covered 643 646 := pair cell643 grid644x646
theorem phi1296 : Nat.totient 1296 = 432 := step (p := 2) (m := 648) (by decide +kernel) (by decide) phi648 (by decide +kernel)
end GoldbachEnergy
