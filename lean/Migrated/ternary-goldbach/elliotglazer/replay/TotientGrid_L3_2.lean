import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_0
import TotientGrid_L2_1
import TotientGrid_L2_2
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell23 : Covered 23 24 := singleton (i := 23) (by rw [show 2*23 = 46 by decide, phi46]; decide +kernel)
theorem phi50 : Nat.totient 50 = 20 := step (p := 2) (m := 25) (by decide +kernel) (by decide) phi25 (by decide +kernel)
theorem phi52 : Nat.totient 52 = 24 := step (p := 2) (m := 26) (by decide +kernel) (by decide) phi26 (by decide +kernel)
theorem phi27 : Nat.totient 27 = 18 := step (p := 3) (m := 9) (by decide +kernel) (by decide) phi9 (by decide +kernel)
theorem cell29 : Covered 29 30 := singleton (i := 29) (by rw [show 2*29 = 58 by decide, phi58]; decide +kernel)
theorem cell31 : Covered 31 32 := singleton (i := 31) (by rw [show 2*31 = 62 by decide, phi62]; decide +kernel)
theorem phi66 : Nat.totient 66 = 20 := step (p := 2) (m := 33) (by decide +kernel) (by decide) phi33 (by decide +kernel)
theorem phi68 : Nat.totient 68 = 32 := step (p := 2) (m := 34) (by decide +kernel) (by decide) phi34 (by decide +kernel)
end GoldbachEnergy
