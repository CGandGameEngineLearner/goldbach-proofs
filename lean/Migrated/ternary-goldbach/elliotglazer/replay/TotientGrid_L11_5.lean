import Totient
import TotientGrid_L0_0
import TotientGrid_L10_7
import TotientGrid_L10_8
import TotientGrid_L10_9
import TotientGrid_L1_0
import TotientGrid_L5_36
import TotientGrid_L5_38
import TotientGrid_L6_27
import TotientGrid_L6_29
import TotientGrid_L8_16
import TotientGrid_L8_18
import TotientGrid_L9_12
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid596x601 : Covered 596 601 := pair grid596x598 grid598x601
theorem grid605x610 : Covered 605 610 := pair grid605x607 grid607x610
theorem grid619x628 : Covered 619 628 := pair grid619x623 grid623x628
theorem grid639x641 : Covered 639 641 := pair cell639 cell640
theorem grid646x650 : Covered 646 650 := pair grid646x648 grid648x650
theorem grid670x673 : Covered 670 673 := pair cell670 grid671x673
theorem grid673x682 : Covered 673 682 := pair grid673x677 grid677x682
theorem grid704x709 : Covered 704 709 := pair grid704x706 grid706x709
end GoldbachEnergy
