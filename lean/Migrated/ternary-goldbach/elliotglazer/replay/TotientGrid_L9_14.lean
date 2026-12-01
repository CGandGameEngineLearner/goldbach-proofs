import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_52
import TotientGrid_L4_54
import TotientGrid_L4_55
import TotientGrid_L4_56
import TotientGrid_L6_34
import TotientGrid_L7_26
import TotientGrid_L8_19
import TotientGrid_L8_20
import TotientGrid_L8_21
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid735x737 : Covered 735 737 := pair cell735 cell736
theorem grid743x746 : Covered 743 746 := pair cell743 grid744x746
theorem grid750x755 : Covered 750 755 := pair grid750x752 grid752x755
theorem grid755x757 : Covered 755 757 := pair cell755 cell756
theorem grid759x764 : Covered 759 764 := pair grid759x761 grid761x764
theorem grid779x782 : Covered 779 782 := pair cell779 grid780x782
theorem grid784x786 : Covered 784 786 := pair cell784 cell785
theorem grid791x793 : Covered 791 793 := pair cell791 cell792
end GoldbachEnergy
