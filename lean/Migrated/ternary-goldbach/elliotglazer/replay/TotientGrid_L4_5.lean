import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_2
import TotientGrid_L3_3
import TotientGrid_L3_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi140 : Nat.totient 140 = 48 := step (p := 2) (m := 70) (by decide +kernel) (by decide) phi70 (by decide +kernel)
theorem cell74 : Covered 74 75 := singleton (i := 74) (by rw [show 2*74 = 148 by decide, phi148]; decide +kernel)
theorem phi150 : Nat.totient 150 = 40 := step (p := 2) (m := 75) (by decide +kernel) (by decide) phi75 (by decide +kernel)
theorem phi152 : Nat.totient 152 = 72 := step (p := 2) (m := 76) (by decide +kernel) (by decide) phi76 (by decide +kernel)
theorem cell77 : Covered 77 78 := singleton (i := 77) (by rw [show 2*77 = 154 by decide, phi154]; decide +kernel)
theorem phi156 : Nat.totient 156 = 48 := step (p := 2) (m := 78) (by decide +kernel) (by decide) phi78 (by decide +kernel)
theorem phi81 : Nat.totient 81 = 54 := step (p := 3) (m := 27) (by decide +kernel) (by decide) phi27 (by decide +kernel)
theorem cell82 : Covered 82 83 := singleton (i := 82) (by rw [show 2*82 = 164 by decide, phi164]; decide +kernel)
end GoldbachEnergy
