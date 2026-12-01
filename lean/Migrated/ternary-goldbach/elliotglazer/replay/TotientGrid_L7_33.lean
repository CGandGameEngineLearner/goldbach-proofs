import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_66
import TotientGrid_L4_68
import TotientGrid_L5_53
import TotientGrid_L6_21
import TotientGrid_L6_43
import TotientGrid_L6_44
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid930x932 : Covered 930 932 := pair cell930 cell931
theorem phi1872 : Nat.totient 1872 = 576 := step (p := 2) (m := 936) (by decide +kernel) (by decide) phi936 (by decide +kernel)
theorem grid940x942 : Covered 940 942 := pair cell940 cell941
theorem cell944 : Covered 944 945 := singleton (i := 944) (by rw [show 2*944 = 1888 by decide, phi1888]; decide +kernel)
theorem cell945 : Covered 945 946 := singleton (i := 945) (by rw [show 2*945 = 1890 by decide, phi1890]; decide +kernel)
theorem grid947x949 : Covered 947 949 := pair cell947 cell948
theorem grid949x951 : Covered 949 951 := pair cell949 cell950
theorem cell952 : Covered 952 953 := singleton (i := 952) (by rw [show 2*952 = 1904 by decide, phi1904]; decide +kernel)
end GoldbachEnergy
