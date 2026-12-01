import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_58
import TotientGrid_L4_59
import TotientGrid_L5_23
import TotientGrid_L5_24
import TotientGrid_L5_47
import TotientGrid_L5_48
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid826x828 : Covered 826 828 := pair cell826 cell827
theorem phi1656 : Nat.totient 1656 = 528 := step (p := 2) (m := 828) (by decide +kernel) (by decide) phi828 (by decide +kernel)
theorem grid830x832 : Covered 830 832 := pair cell830 cell831
theorem cell836 : Covered 836 837 := singleton (i := 836) (by rw [show 2*836 = 1672 by decide, phi1672]; decide +kernel)
theorem cell837 : Covered 837 838 := singleton (i := 837) (by rw [show 2*837 = 1674 by decide, phi1674]; decide +kernel)
theorem grid844x846 : Covered 844 846 := pair cell844 cell845
theorem cell846 : Covered 846 847 := singleton (i := 846) (by rw [show 2*846 = 1692 by decide, phi1692]; decide +kernel)
theorem phi1696 : Nat.totient 1696 = 832 := step (p := 2) (m := 848) (by decide +kernel) (by decide) phi848 (by decide +kernel)
end GoldbachEnergy
