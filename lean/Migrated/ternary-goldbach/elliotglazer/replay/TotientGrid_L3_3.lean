import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_1
import TotientGrid_L2_2
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi70 : Nat.totient 70 = 24 := step (p := 2) (m := 35) (by decide +kernel) (by decide) phi35 (by decide +kernel)
theorem cell37 : Covered 37 38 := singleton (i := 37) (by rw [show 2*37 = 74 by decide, phi74]; decide +kernel)
theorem phi76 : Nat.totient 76 = 36 := step (p := 2) (m := 38) (by decide +kernel) (by decide) phi38 (by decide +kernel)
theorem phi78 : Nat.totient 78 = 24 := step (p := 2) (m := 39) (by decide +kernel) (by decide) phi39 (by decide +kernel)
theorem cell41 : Covered 41 42 := singleton (i := 41) (by rw [show 2*41 = 82 by decide, phi82]; decide +kernel)
theorem cell43 : Covered 43 44 := singleton (i := 43) (by rw [show 2*43 = 86 by decide, phi86]; decide +kernel)
theorem phi45 : Nat.totient 45 = 24 := step (p := 3) (m := 15) (by decide +kernel) (by decide) phi15 (by decide +kernel)
theorem phi92 : Nat.totient 92 = 44 := step (p := 2) (m := 46) (by decide +kernel) (by decide) phi46 (by decide +kernel)
end GoldbachEnergy
