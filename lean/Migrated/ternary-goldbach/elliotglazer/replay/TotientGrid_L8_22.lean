import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_58
import TotientGrid_L4_61
import TotientGrid_L5_47
import TotientGrid_L7_14
import TotientGrid_L7_28
import TotientGrid_L7_29
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid823x828 : Covered 823 828 := pair grid823x825 grid825x828
theorem grid828x830 : Covered 828 830 := pair cell828 cell829
theorem phi1664 : Nat.totient 1664 = 768 := step (p := 2) (m := 832) (by decide +kernel) (by decide) phi832 (by decide +kernel)
theorem grid834x837 : Covered 834 837 := pair cell834 grid835x837
theorem cell840 : Covered 840 841 := singleton (i := 840) (by rw [show 2*840 = 1680 by decide, phi1680]; decide +kernel)
theorem grid841x846 : Covered 841 846 := pair grid841x843 grid843x846
theorem grid848x850 : Covered 848 850 := pair cell848 cell849
theorem grid850x855 : Covered 850 855 := pair grid850x852 grid852x855
end GoldbachEnergy
