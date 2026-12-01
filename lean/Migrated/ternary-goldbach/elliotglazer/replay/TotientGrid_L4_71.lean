import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_24
import TotientGrid_L3_36
import TotientGrid_L3_69
import TotientGrid_L3_70
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell989 : Covered 989 990 := singleton (i := 989) (by rw [show 2*989 = 1978 by decide, phi1978]; decide +kernel)
theorem cell993 : Covered 993 994 := singleton (i := 993) (by rw [show 2*993 = 1986 by decide, phi1986]; decide +kernel)
theorem phi1988 : Nat.totient 1988 = 840 := step (p := 2) (m := 994) (by decide +kernel) (by decide) phi994 (by decide +kernel)
theorem cell995 : Covered 995 996 := singleton (i := 995) (by rw [show 2*995 = 1990 by decide, phi1990]; decide +kernel)
theorem cell998 : Covered 998 999 := singleton (i := 998) (by rw [show 2*998 = 1996 by decide, phi1996]; decide +kernel)
theorem phi999 : Nat.totient 999 = 648 := step (p := 3) (m := 333) (by decide +kernel) (by decide) phi333 (by decide +kernel)
theorem phi2002 : Nat.totient 2002 = 720 := step (p := 2) (m := 1001) (by decide +kernel) (by decide) phi1001 (by decide +kernel)
theorem phi2004 : Nat.totient 2004 = 664 := step (p := 2) (m := 1002) (by decide +kernel) (by decide) phi1002 (by decide +kernel)
end GoldbachEnergy
