import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_66
import TotientGrid_L4_67
import TotientGrid_L5_27
import TotientGrid_L5_53
import TotientGrid_L5_54
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid937x939 : Covered 937 939 := pair cell937 cell938
theorem cell940 : Covered 940 941 := singleton (i := 940) (by rw [show 2*940 = 1880 by decide, phi1880]; decide +kernel)
theorem grid942x944 : Covered 942 944 := pair cell942 cell943
theorem phi1888 : Nat.totient 1888 = 928 := step (p := 2) (m := 944) (by decide +kernel) (by decide) phi944 (by decide +kernel)
theorem phi1890 : Nat.totient 1890 = 432 := step (p := 2) (m := 945) (by decide +kernel) (by decide) phi945 (by decide +kernel)
theorem cell948 : Covered 948 949 := singleton (i := 948) (by rw [show 2*948 = 1896 by decide, phi1896]; decide +kernel)
theorem cell950 : Covered 950 951 := singleton (i := 950) (by rw [show 2*950 = 1900 by decide, phi1900]; decide +kernel)
theorem phi1904 : Nat.totient 1904 = 768 := step (p := 2) (m := 952) (by decide +kernel) (by decide) phi952 (by decide +kernel)
end GoldbachEnergy
