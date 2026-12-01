import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_64
import TotientGrid_L4_67
import TotientGrid_L6_43
import TotientGrid_L6_44
import TotientGrid_L7_32
import TotientGrid_L7_33
import TotientGrid_L9_16
import TotientGrid_L9_17
import TotientGrid_L9_18
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell896 : Covered 896 897 := singleton (i := 896) (by rw [show 2*896 = 1792 by decide, phi1792]; decide +kernel)
theorem grid898x901 : Covered 898 901 := pair cell898 grid899x901
theorem grid910x914 : Covered 910 914 := pair grid910x912 grid912x914
theorem grid914x919 : Covered 914 919 := pair grid914x916 grid916x919
theorem grid919x928 : Covered 919 928 := pair grid919x923 grid923x928
theorem grid928x932 : Covered 928 932 := pair grid928x930 grid930x932
theorem grid934x937 : Covered 934 937 := pair cell934 grid935x937
theorem grid942x947 : Covered 942 947 := pair grid942x944 grid944x947
end GoldbachEnergy
