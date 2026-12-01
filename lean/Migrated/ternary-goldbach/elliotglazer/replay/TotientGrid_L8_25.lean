import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_66
import TotientGrid_L4_66
import TotientGrid_L4_67
import TotientGrid_L4_68
import TotientGrid_L5_54
import TotientGrid_L7_32
import TotientGrid_L7_33
import TotientGrid_L7_34
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid923x925 : Covered 923 925 := pair cell923 cell924
theorem cell928 : Covered 928 929 := singleton (i := 928) (by rw [show 2*928 = 1856 by decide, phi1856]; decide +kernel)
theorem cell936 : Covered 936 937 := singleton (i := 936) (by rw [show 2*936 = 1872 by decide, phi1872]; decide +kernel)
theorem grid939x942 : Covered 939 942 := pair cell939 grid940x942
theorem grid945x947 : Covered 945 947 := pair cell945 cell946
theorem grid947x951 : Covered 947 951 := pair grid947x949 grid949x951
theorem grid951x953 : Covered 951 953 := pair cell951 cell952
theorem grid953x956 : Covered 953 956 := pair cell953 grid954x956
end GoldbachEnergy
