import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_60
import TotientGrid_L4_61
import TotientGrid_L5_48
import TotientGrid_L6_18
import TotientGrid_L6_39
import TotientGrid_L6_40
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid835x837 : Covered 835 837 := pair cell835 cell836
theorem grid837x839 : Covered 837 839 := pair cell837 cell838
theorem phi1680 : Nat.totient 1680 = 384 := step (p := 2) (m := 840) (by decide +kernel) (by decide) phi840 (by decide +kernel)
theorem grid843x846 : Covered 843 846 := pair cell843 grid844x846
theorem grid846x848 : Covered 846 848 := pair cell846 cell847
theorem cell848 : Covered 848 849 := singleton (i := 848) (by rw [show 2*848 = 1696 by decide, phi1696]; decide +kernel)
theorem grid850x852 : Covered 850 852 := pair cell850 cell851
theorem grid852x855 : Covered 852 855 := pair cell852 grid853x855
end GoldbachEnergy
