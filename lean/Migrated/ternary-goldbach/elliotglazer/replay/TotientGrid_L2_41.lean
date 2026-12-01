import Totient
import TotientGrid_L0_0
import TotientGrid_L1_19
import TotientGrid_L1_2
import TotientGrid_L1_4
import TotientGrid_L1_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi871 : Nat.totient 871 = 792 := step (p := 13) (m := 67) (by decide +kernel) (by decide) phi67 (by decide +kernel)
theorem phi1754 : Nat.totient 1754 = 876 := step (p := 2) (m := 877) (by decide +kernel) (by decide) phi877 (by decide +kernel)
theorem phi879 : Nat.totient 879 = 584 := step (p := 3) (m := 293) (by decide +kernel) (by decide) phi293 (by decide +kernel)
theorem phi1762 : Nat.totient 1762 = 880 := step (p := 2) (m := 881) (by decide +kernel) (by decide) phi881 (by decide +kernel)
theorem phi1766 : Nat.totient 1766 = 882 := step (p := 2) (m := 883) (by decide +kernel) (by decide) phi883 (by decide +kernel)
theorem phi1774 : Nat.totient 1774 = 886 := step (p := 2) (m := 887) (by decide +kernel) (by decide) phi887 (by decide +kernel)
theorem phi889 : Nat.totient 889 = 756 := step (p := 7) (m := 127) (by decide +kernel) (by decide) phi127 (by decide +kernel)
theorem phi893 : Nat.totient 893 = 828 := step (p := 19) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
end GoldbachEnergy
