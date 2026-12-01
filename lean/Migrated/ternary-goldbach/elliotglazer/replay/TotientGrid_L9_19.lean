import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_71
import TotientGrid_L6_47
import TotientGrid_L6_48
import TotientGrid_L6_49
import TotientGrid_L7_36
import TotientGrid_L8_26
import TotientGrid_L8_27
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid989x992 : Covered 989 992 := pair cell989 grid990x992
theorem grid992x994 : Covered 992 994 := pair cell992 cell993
theorem grid999x1001 : Covered 999 1001 := pair cell999 cell1000
theorem cell1008 : Covered 1008 1009 := singleton (i := 1008) (by rw [show 2*1008 = 2016 by decide, phi2016]; decide +kernel)
theorem grid1010x1015 : Covered 1010 1015 := pair grid1010x1012 grid1012x1015
theorem grid1020x1024 : Covered 1020 1024 := pair grid1020x1022 grid1022x1024
theorem grid1029x1033 : Covered 1029 1033 := pair grid1029x1031 grid1031x1033
theorem grid1033x1038 : Covered 1033 1038 := pair grid1033x1035 grid1035x1038
end GoldbachEnergy
