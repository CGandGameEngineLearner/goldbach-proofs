import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell1 : Covered 1 2 := singleton (i := 1) (by rw [show 2*1 = 2 by decide, phi2]; decide +kernel)
theorem phi4 : Nat.totient 4 = 2 := step (p := 2) (m := 2) (by decide +kernel) (by decide) phi2 (by decide +kernel)
theorem phi6 : Nat.totient 6 = 2 := step (p := 2) (m := 3) (by decide +kernel) (by decide) phi3 (by decide +kernel)
theorem phi10 : Nat.totient 10 = 4 := step (p := 2) (m := 5) (by decide +kernel) (by decide) phi5 (by decide +kernel)
theorem phi14 : Nat.totient 14 = 6 := step (p := 2) (m := 7) (by decide +kernel) (by decide) phi7 (by decide +kernel)
theorem phi9 : Nat.totient 9 = 6 := step (p := 3) (m := 3) (by decide +kernel) (by decide) phi3 (by decide +kernel)
theorem phi22 : Nat.totient 22 = 10 := step (p := 2) (m := 11) (by decide +kernel) (by decide) phi11 (by decide +kernel)
theorem phi26 : Nat.totient 26 = 12 := step (p := 2) (m := 13) (by decide +kernel) (by decide) phi13 (by decide +kernel)
end GoldbachEnergy
