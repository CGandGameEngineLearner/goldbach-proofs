import Totient
import TotientGrid_L0_0
import TotientGrid_L10_12
import TotientGrid_L10_13
import TotientGrid_L10_6
import TotientGrid_L1_0
import TotientGrid_L3_68
import TotientGrid_L4_68
import TotientGrid_L4_72
import TotientGrid_L6_43
import TotientGrid_L7_35
import TotientGrid_L9_17
import TotientGrid_L9_18
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid932x937 : Covered 932 937 := pair grid932x934 grid934x937
theorem grid937x947 : Covered 937 947 := pair grid937x942 grid942x947
theorem grid960x962 : Covered 960 962 := pair cell960 cell961
theorem grid971x974 : Covered 971 974 := pair cell971 grid972x974
theorem grid983x992 : Covered 983 992 := pair grid983x987 grid987x992
theorem grid996x1001 : Covered 996 1001 := pair grid996x998 grid998x1001
theorem grid1007x1010 : Covered 1007 1010 := pair cell1007 grid1008x1010
theorem phi2048 : Nat.totient 2048 = 1024 := step (p := 2) (m := 1024) (by decide +kernel) (by decide) phi1024 (by decide +kernel)
end GoldbachEnergy
