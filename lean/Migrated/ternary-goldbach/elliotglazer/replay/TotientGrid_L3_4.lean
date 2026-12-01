import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_1
import TotientGrid_L2_2
import TotientGrid_L2_3
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell47 : Covered 47 48 := singleton (i := 47) (by rw [show 2*47 = 94 by decide, phi94]; decide +kernel)
theorem phi98 : Nat.totient 98 = 42 := step (p := 2) (m := 49) (by decide +kernel) (by decide) phi49 (by decide +kernel)
theorem phi102 : Nat.totient 102 = 32 := step (p := 2) (m := 51) (by decide +kernel) (by decide) phi51 (by decide +kernel)
theorem cell53 : Covered 53 54 := singleton (i := 53) (by rw [show 2*53 = 106 by decide, phi106]; decide +kernel)
theorem phi110 : Nat.totient 110 = 40 := step (p := 2) (m := 55) (by decide +kernel) (by decide) phi55 (by decide +kernel)
theorem phi114 : Nat.totient 114 = 36 := step (p := 2) (m := 57) (by decide +kernel) (by decide) phi57 (by decide +kernel)
theorem phi116 : Nat.totient 116 = 56 := step (p := 2) (m := 58) (by decide +kernel) (by decide) phi58 (by decide +kernel)
theorem cell59 : Covered 59 60 := singleton (i := 59) (by rw [show 2*59 = 118 by decide, phi118]; decide +kernel)
end GoldbachEnergy
