import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L1_1
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi15 : Nat.totient 15 = 8 := step (p := 3) (m := 5) (by decide +kernel) (by decide) phi5 (by decide +kernel)
theorem phi34 : Nat.totient 34 = 16 := step (p := 2) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi38 : Nat.totient 38 = 18 := step (p := 2) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi21 : Nat.totient 21 = 12 := step (p := 3) (m := 7) (by decide +kernel) (by decide) phi7 (by decide +kernel)
theorem phi46 : Nat.totient 46 = 22 := step (p := 2) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi25 : Nat.totient 25 = 20 := step (p := 5) (m := 5) (by decide +kernel) (by decide) phi5 (by decide +kernel)
theorem phi58 : Nat.totient 58 = 28 := step (p := 2) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi62 : Nat.totient 62 = 30 := step (p := 2) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
end GoldbachEnergy
