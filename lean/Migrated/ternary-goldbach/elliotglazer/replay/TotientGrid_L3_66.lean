import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_43
import TotientGrid_L2_44
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell937 : Covered 937 938 := singleton (i := 937) (by rw [show 2*937 = 1874 by decide, phi1874]; decide +kernel)
theorem phi1878 : Nat.totient 1878 = 624 := step (p := 2) (m := 939) (by decide +kernel) (by decide) phi939 (by decide +kernel)
theorem cell941 : Covered 941 942 := singleton (i := 941) (by rw [show 2*941 = 1882 by decide, phi1882]; decide +kernel)
theorem phi1886 : Nat.totient 1886 = 880 := step (p := 2) (m := 943) (by decide +kernel) (by decide) phi943 (by decide +kernel)
theorem cell947 : Covered 947 948 := singleton (i := 947) (by rw [show 2*947 = 1894 by decide, phi1894]; decide +kernel)
theorem phi1898 : Nat.totient 1898 = 864 := step (p := 2) (m := 949) (by decide +kernel) (by decide) phi949 (by decide +kernel)
theorem phi1902 : Nat.totient 1902 = 632 := step (p := 2) (m := 951) (by decide +kernel) (by decide) phi951 (by decide +kernel)
theorem cell953 : Covered 953 954 := singleton (i := 953) (by rw [show 2*953 = 1906 by decide, phi1906]; decide +kernel)
end GoldbachEnergy
