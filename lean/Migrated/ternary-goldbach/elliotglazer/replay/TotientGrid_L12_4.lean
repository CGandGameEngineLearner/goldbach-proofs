import Totient
import TotientGrid_L0_0
import TotientGrid_L10_10
import TotientGrid_L10_9
import TotientGrid_L11_5
import TotientGrid_L11_6
import TotientGrid_L1_0
import TotientGrid_L3_54
import TotientGrid_L6_31
import TotientGrid_L8_17
import TotientGrid_L9_13
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid646x655 : Covered 646 655 := pair grid646x650 grid650x655
theorem grid668x673 : Covered 668 673 := pair grid668x670 grid670x673
theorem grid673x691 : Covered 673 691 := pair grid673x682 grid682x691
theorem grid700x709 : Covered 700 709 := pair grid700x704 grid704x709
theorem grid718x728 : Covered 718 728 := pair grid718x723 grid723x728
theorem grid728x737 : Covered 728 737 := pair grid728x732 grid732x737
theorem grid746x764 : Covered 746 764 := pair grid746x755 grid755x764
theorem grid768x770 : Covered 768 770 := pair cell768 cell769
end GoldbachEnergy
