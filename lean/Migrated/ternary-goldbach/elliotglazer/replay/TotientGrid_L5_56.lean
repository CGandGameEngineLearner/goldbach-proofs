import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_35
import TotientGrid_L4_70
import TotientGrid_L4_71
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell986 : Covered 986 987 := singleton (i := 986) (by rw [show 2*986 = 1972 by decide, phi1972]; decide +kernel)
theorem cell987 : Covered 987 988 := singleton (i := 987) (by rw [show 2*987 = 1974 by decide, phi1974]; decide +kernel)
theorem phi1976 : Nat.totient 1976 = 864 := step (p := 2) (m := 988) (by decide +kernel) (by decide) phi988 (by decide +kernel)
theorem cell994 : Covered 994 995 := singleton (i := 994) (by rw [show 2*994 = 1988 by decide, phi1988]; decide +kernel)
theorem phi1992 : Nat.totient 1992 = 656 := step (p := 2) (m := 996) (by decide +kernel) (by decide) phi996 (by decide +kernel)
theorem phi1998 : Nat.totient 1998 = 648 := step (p := 2) (m := 999) (by decide +kernel) (by decide) phi999 (by decide +kernel)
theorem cell1001 : Covered 1001 1002 := singleton (i := 1001) (by rw [show 2*1001 = 2002 by decide, phi2002]; decide +kernel)
theorem cell1002 : Covered 1002 1003 := singleton (i := 1002) (by rw [show 2*1002 = 2004 by decide, phi2004]; decide +kernel)
end GoldbachEnergy
