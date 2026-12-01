import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_52
import TotientGrid_L5_40
import TotientGrid_L6_31
import TotientGrid_L6_33
import TotientGrid_L6_34
import TotientGrid_L8_18
import TotientGrid_L9_12
import TotientGrid_L9_13
import TotientGrid_L9_14
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid677x682 : Covered 677 682 := pair grid677x679 grid679x682
theorem grid682x691 : Covered 682 691 := pair grid682x686 grid686x691
theorem grid691x700 : Covered 691 700 := pair grid691x695 grid695x700
theorem grid704x706 : Covered 704 706 := pair cell704 cell705
theorem grid720x723 : Covered 720 723 := pair cell720 grid721x723
theorem grid728x732 : Covered 728 732 := pair grid728x730 grid730x732
theorem grid734x737 : Covered 734 737 := pair cell734 grid735x737
theorem grid741x746 : Covered 741 746 := pair grid741x743 grid743x746
end GoldbachEnergy
