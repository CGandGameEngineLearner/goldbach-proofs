import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_65
import TotientGrid_L4_65
import TotientGrid_L5_52
import TotientGrid_L5_53
import TotientGrid_L6_44
import TotientGrid_L7_32
import TotientGrid_L8_24
import TotientGrid_L8_25
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid901x910 : Covered 901 910 := pair grid901x905 grid905x910
theorem grid912x914 : Covered 912 914 := pair cell912 cell913
theorem grid916x919 : Covered 916 919 := pair cell916 grid917x919
theorem grid919x923 : Covered 919 923 := pair grid919x921 grid921x923
theorem grid923x928 : Covered 923 928 := pair grid923x925 grid925x928
theorem grid928x930 : Covered 928 930 := pair cell928 cell929
theorem grid935x937 : Covered 935 937 := pair cell935 cell936
theorem grid937x942 : Covered 937 942 := pair grid937x939 grid939x942
end GoldbachEnergy
