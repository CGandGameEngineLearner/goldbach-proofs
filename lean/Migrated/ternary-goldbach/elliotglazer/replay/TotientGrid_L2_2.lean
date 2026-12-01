import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L1_1
import TotientGrid_L1_2
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi33 : Nat.totient 33 = 20 := step (p := 3) (m := 11) (by decide +kernel) (by decide) phi11 (by decide +kernel)
theorem phi35 : Nat.totient 35 = 24 := step (p := 5) (m := 7) (by decide +kernel) (by decide) phi7 (by decide +kernel)
theorem phi74 : Nat.totient 74 = 36 := step (p := 2) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi39 : Nat.totient 39 = 24 := step (p := 3) (m := 13) (by decide +kernel) (by decide) phi13 (by decide +kernel)
theorem phi82 : Nat.totient 82 = 40 := step (p := 2) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem phi86 : Nat.totient 86 = 42 := step (p := 2) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi94 : Nat.totient 94 = 46 := step (p := 2) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem phi49 : Nat.totient 49 = 42 := step (p := 7) (m := 7) (by decide +kernel) (by decide) phi7 (by decide +kernel)
end GoldbachEnergy
